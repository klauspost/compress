#!/usr/bin/env python3
"""Checks that the assembly that zstd uses is what the proofs in this directory are about, and that the proofs hold.

  0. Fetches Verified Garbage's instruction models and upstream zstd's specification of the format, at the commits in REPOS, and go2lean, at
     the commit that go/check.py names.
  1. Writes the listings, the files Code.lean, from the assembly, and has go2lean write a model in Lean of the Go code
     around it. Git keeps neither.
  2. The proofs cover every assembly function that zstd uses, for any system or build tag, but for those in OTHERS.
  3. Lean accepts every proof, and so does leanchecker, which gives each one to Lean's kernel again. The proofs use only
     Lean's three standard axioms, and for the Go code those that its trusted functions keep their contracts.
  4. The proved listings are, byte for byte, the machine code that Go links.
go/check.py does the parts for the Go code.

Needs git, lake and go. Adapted from pierrec/lz4's proofs/check."""
import concurrent.futures,os,re,shutil,subprocess,sys,tempfile
sys.dont_write_bytecode=True; sys.stdout.reconfigure(line_buffering=True)
D=os.path.dirname(os.path.abspath(__file__)); os.chdir(os.path.dirname(D)); sys.path.insert(0,D)
import gaps,gen,match
MODULE='github.com/klauspost/compress/'
def die(*a): print('FAIL:',*a); sys.exit(1)
def go(stage):
    if subprocess.run([sys.executable,'go/check.py',stage]).returncode: sys.exit(1)

# The files that it uses of each repository. Git names a commit by a hash of its files, so this fixes what they say.
REPOS={'verified-garbage':('https://github.com/pyca/verified-garbage','5dc5451069df4f38adb965d7b678796b816e373a',['/lean/VerifiedGarbage/TCB/','/LICENSE*']),
  'zstd':('https://github.com/facebook/zstd','9943ea1f2693dc150750b9b90ab728544431091d',['/contrib/verified/spec/Zstd/*.lean','/LICENSE'])}
for name,(url,commit,files) in REPOS.items():
    repo='.lake/'+name
    def git(*a): return subprocess.run(['git','-C',repo,*a],check=True,capture_output=True,text=True).stdout.strip()
    def have():
        try: return git('rev-parse','--show-prefix','HEAD').split()==[commit] and not git('status','--porcelain')
        except (OSError,subprocess.CalledProcessError): return False
    if not have():
        shutil.rmtree(repo,ignore_errors=True); os.makedirs(repo)
        try:
            git('init','-q'); git('remote','add','origin',url)
            git('sparse-checkout','set','--no-cone',*files)
            git('fetch','-q','--depth=1','--filter=blob:none','origin',commit); git('-c','advice.detachedHead=false','checkout','-q',commit)
        except subprocess.CalledProcessError as e: die('cannot fetch',url+':',e.stderr.strip())
        if not have(): die(repo,'is not',url,'at',commit)
    print(f'fetched: {name} at',commit[:12])
go('fetch')

for n in gen.FUNCS:
    out=f'Zstd/{n}/Code.lean'
    r=subprocess.run([sys.executable,'-I','check/gen.py',n],capture_output=True,text=True)
    if r.returncode: die('gen.py does not know something in',gen.FUNCS[n]['file'][3:]+':',r.stderr.strip().split('\n')[-1])
    if os.path.exists(out) and r.stdout==open(out).read(): continue
    os.makedirs(os.path.dirname(out),exist_ok=True); open(out,'w').write(r.stdout); print('wrote',out,'from',gen.FUNCS[n]['file'][3:]+'_*.s')
print('listings: up to date with the assembly')
go('model')

# Each proved function: the architecture, the package, the name, and the size of its frame.
FUNCS=[(a,os.path.dirname(F['file'][3:]),n,F['frame']) for F in gen.FUNCS.values() for a,n in gen.fns(F)]
PROVED={}
for F in gen.FUNCS.values():
    for a,n in gen.fns(F): PROVED.setdefault(f'{F["file"][3:]}_{a}.s',[]).append(n)
# Assembly that zstd uses and that has no proof here.
OTHERS={'zstd/seqdec_arm.s':['sequenceDecs_decodeSync_arm'],
  'internal/cpuinfo/cpuinfo_amd64.s':['x86extensions']}
# The assembly of the other formats. zstd uses none of it, which `go list` confirms below.
ELSEWHERE=('flate','s2')
for a in('amd64','arm64','arm'):
    deps=subprocess.run(['go','list','-deps','./zstd'],cwd='..',env=dict(os.environ,GOOS='linux',GOARCH=a),capture_output=True,text=True,check=True).stdout.split()
    if (x:=[d for d in deps if d.startswith(tuple(MODULE+e for e in ELSEWHERE))]): die('zstd now uses',*x)
# Reads the files, and not what Go builds from them, which depends on the system and on build tags.
found={}
for p,ds,fs in os.walk('..'):
    ds[:]=[d for d in ds if not d.startswith('.') and os.path.relpath(os.path.join(p,d),'..') not in('proofs',*ELSEWHERE)]
    for f in fs:
        if not f.endswith(('.s','.S','.h','.syso')): continue
        n=os.path.relpath(os.path.join(p,f),'..'); text=re.sub(r'//.*','',open(os.path.join(p,f),errors='replace').read())
        found[n]=re.findall(r'\bTEXT\b\s*·?([^\s,(]*)',text)
        # A condition could make a proved function another one on another system. asm.py knows macros.
        if n in PROVED and (x:={l for l in map(str.strip,text.split('\n')) if re.match(r'#(?!define\b)',l)}-{'#include "textflag.h"'}): die(n,'has preprocessor lines that the proofs do not cover:',*sorted(x))
listed={n:PROVED.get(n,[])+OTHERS.get(n,[]) for n in PROVED|OTHERS}
for n in sorted(found.keys()|listed.keys()):
    have,want=set(found.get(n,[])),set(listed.get(n,[]))
    if n not in listed or have-want: die('assembly with no proof:',n,*sorted(have-want),'- prove it, or list it in OTHERS in check/check.py')
    if n not in found or want-have: die('check/check.py lists assembly that is not there:',n,*sorted(want-have))
    if len(found[n])!=len(have): die(n,'has a function twice:',*found[n])
print('functions: all assembly that zstd uses is proved, but for',*(f'{n} ({", ".join(fns)})' for n,fns in OTHERS.items()))

def states(k,a):
    """What the theorem of a function states: the names of its Pre, of what it may read and write, of its Post and of its listing, and how far its arguments are from the stack pointer."""
    n=f'Zstd.{k}.'; names=[n+x for x in('Pre','Given.rd','Given.wr','Post')]; more=[]
    if k in('Sum','Blocks'): n='Zstd.Xxh.'; names=[n+k+'Pre',n+f'Given.{k.lower()}Rd',n+f'{k.lower()}Wr',n+k+'Post']; more=[n+'Given.primes']
    f=gen.FUNCS[k]['frame']
    return names+[f'Zstd.{a}.'+dict(Sync='syn',Blocks='blk').get(k,k.lower())]+more,8+((f+8 if a=='AMD64' else match.Arm64.n(f)) if f else 0)
THEOREMS={f'Zstd.{a}.{F["theorem"]}':states(k,a) for k,F in gen.FUNCS.items() for a in('AMD64','ARM64')}
for p,_,fs in os.walk('Zstd'):
    for f in fs:
        if f.endswith('.lean') and re.search(r'\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|implemented_by|extern|skipKernelTC)\b',open(os.path.join(p,f)).read()): die('not allowed in a proof:',os.path.join(p,f))
r=subprocess.run(['lake','build','Zstd','VerifiedGarbage.TCB.X86_64.Encode','VerifiedGarbage.TCB.AArch64.Encode'],capture_output=True,text=True); out=r.stdout+r.stderr
if r.returncode:
    # A signal, as when memory runs out, leaves no error to print.
    print('\n'.join(re.findall(r'^error: .*(?:\n(?!\S+ \[|\w+: ).*){0,20}',out,re.M))[:8000] or out[-2000:])
    die(f'lake build, exit status {r.returncode}. If the assembly has changed, the proofs about what changed need repair')
if g:=gaps.warned(out): die('a proof has a gap:','\n'.join(g))
mods=sorted(os.path.join(p,f)[:-5].replace(os.sep,'.') for p,_,fs in os.walk('Zstd') for f in fs if f.endswith('.lean'))
STD=['propext','Classical.choice','Quot.sound']
n,out=gaps.audit(mods,STD,{t:('run',STD,*x) for t,x in THEOREMS.items()})
if not n: die('axioms:',out[:4000])
# One process for each, so that memory does not add up.
with concurrent.futures.ThreadPoolExecutor(min(4,len(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else os.cpu_count() or 1)) as ex:
    for m,r in zip(mods,ex.map(lambda m:subprocess.run(['lake','env','leanchecker',m],capture_output=True,text=True),mods)):
        if r.returncode: ex.shutdown(cancel_futures=True); die('leanchecker:',m,(r.stdout+r.stderr)[-4000:])
print(f'proofs: Lean accepts all {len(THEOREMS)} theorems and the {n} declarations that they are made of, and leanchecker all {len(mods)} modules')
go('proofs')

r=subprocess.run(['lake','env','lean','check/Dump.lean'],capture_output=True,text=True)
if r.returncode: die('Dump.lean',r.stdout[-2000:]+r.stderr[-2000:])
listings={n:match.listing(b) for n,_,b in(p.partition('\n') for p in re.split(r'^== ',r.stdout,flags=re.M)[1:])}
with tempfile.TemporaryDirectory() as T:
    for arch,A in dict(amd64=match.Amd64,arm64=match.Arm64).items():
        for pkg in sorted({p for a,p,_,_ in FUNCS if a==arch}):
            bin=f'{T}/{arch}.test'; subprocess.run(['go','test','-c','-o',bin,'./'+pkg],cwd='..',env=dict(os.environ,GOARCH=arch,GOOS='linux',CGO_ENABLED='0'),check=True)
            symbols=match.linked(bin)
            for a,p,fn,frame in FUNCS:
                if (a,p)!=(arch,pkg): continue
                try: l,n=match.match(A,listings[f'{arch} {os.path.basename(pkg)}.{fn}'],symbols,MODULE+pkg,fn,frame)
                except match.Mismatch as e: die(arch,fn,'is not the proved listing:',*e.args)
                print(f'machine code: {arch} {fn}, {l} labels and {n} instructions, with padding, agree')
go('report')
print('ok')
