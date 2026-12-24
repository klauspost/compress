#!/usr/bin/env python3
"""Checks that the assembly that zstd uses is what the proofs in this directory are about, and that the proofs hold.

  0. Fetches Verified Garbage's instruction models, at the commit VG, into .lake/verified-garbage.
  1. Writes the listings, the files Code.lean, from the assembly. Git does not keep them.
  2. The proofs cover every assembly function that zstd uses, for any system or build tag, but for those in OTHERS.
  3. Lean accepts every proof, from Lean's three standard axioms alone, and so does leanchecker, which gives each one to
     Lean's kernel again.
  4. The proved listings are, instruction by instruction, the machine code that Go links.

Needs git, lake, go, and GNU binutils for x86-64 and for aarch64-linux-gnu. Adapted from pierrec/lz4's proofs/check."""
import concurrent.futures,os,re,shutil,subprocess,sys,tempfile
sys.dont_write_bytecode=True
D=os.path.dirname(os.path.abspath(__file__)); os.chdir(os.path.dirname(D)); sys.path.insert(0,D)
import gen,match
MODULE='github.com/klauspost/compress/'
def die(*a): print('FAIL:',*a); sys.exit(1)

# Git names a commit by a hash of its files, so this fixes what the models say.
VG='c3b7fdb2b79392c81bcec09b60d6bc041c2ccfe4'
def git(*a): return subprocess.run(['git','-C','.lake/verified-garbage',*a],check=True,capture_output=True,text=True).stdout.strip()
def have():
    try: return git('rev-parse','--show-prefix','HEAD').split()==[VG] and not git('status','--porcelain')
    except (OSError,subprocess.CalledProcessError): return False
if not have():
    shutil.rmtree('.lake/verified-garbage',ignore_errors=True); os.makedirs('.lake/verified-garbage')
    try:
        git('init','-q'); git('remote','add','origin','https://github.com/pyca/verified-garbage')
        git('sparse-checkout','set','--no-cone','/lean/VerifiedGarbage/TCB/','/LICENSE*')
        git('fetch','-q','--depth=1','--filter=blob:none','origin',VG); git('-c','advice.detachedHead=false','checkout','-q',VG)
    except subprocess.CalledProcessError as e: die('cannot fetch Verified Garbage:',e.stderr.strip())
    if not have(): die('.lake/verified-garbage is not Verified Garbage at',VG)
print('models: Verified Garbage at',VG[:12])

for n in gen.FUNCS:
    out=f'Zstd/{n}/Code.lean'
    r=subprocess.run([sys.executable,'-I','check/gen.py',n],capture_output=True,text=True)
    if r.returncode: die('gen.py does not know something in',gen.FUNCS[n]['file'][3:]+':',r.stderr.strip().split('\n')[-1])
    if os.path.exists(out) and r.stdout==open(out).read(): continue
    os.makedirs(os.path.dirname(out),exist_ok=True); open(out,'w').write(r.stdout); print('wrote',out)
print('listings: up to date with the assembly')

# Each proved function: the architecture, the package, the name, and the size of its frame.
FUNCS=[(a,os.path.dirname(F['file'][3:]),n,F['frame']) for F in gen.FUNCS.values() for a,n in gen.fns(F)]
PROVED={}
for F in gen.FUNCS.values():
    for a,n in gen.fns(F): PROVED.setdefault(f'{F["file"][3:]}_{a}.s',[]).append(n)
# Assembly that zstd uses and that has no proof here.
OTHERS={'zstd/seqdec_arm.s':['sequenceDecs_decodeSync_arm'],
  'huff0/decompress_amd64.s':['decompress1x_main_loop_amd64', 'decompress1x_8b_main_loop_amd64', 'decompress1x_4b_main_loop_amd64', 'decompress1x_main_loop_bmi2', 'decompress1x_8b_main_loop_bmi2', 'decompress1x_4b_main_loop_bmi2', 'decompress4x_main_loop_amd64', 'decompress4x_8b_main_loop_amd64', 'decompress4x_4b_main_loop_amd64', 'decompress4x_main_loop_bmi2', 'decompress4x_8b_main_loop_bmi2', 'decompress4x_4b_main_loop_bmi2'],
  'huff0/decompress_arm64.s':['decompress1x_main_loop_arm64', 'decompress1x_8b_main_loop_arm64', 'decompress1x_4b_main_loop_arm64', 'decompress4x_main_loop_arm64', 'decompress4x_8b_main_loop_arm64', 'decompress4x_4b_main_loop_arm64'],
  'zstd/seqenc_amd64.s':['encodeSeqs_amd64', 'encodeSeqs_bmi2'],
  'zstd/seqenc_arm64.s':['encodeSeqs_arm64'],
  'zstd/seqdec_amd64.s':['sequenceDecs_decode_amd64', 'sequenceDecs_decode_56_amd64', 'sequenceDecs_decode_bmi2', 'sequenceDecs_decode_56_bmi2', 'sequenceDecs_executeSimple_amd64', 'sequenceDecs_executeSimple_safe_amd64', 'sequenceDecs_decodeSync_amd64', 'sequenceDecs_decodeSync_56_amd64', 'sequenceDecs_decodeSync_safe_amd64', 'sequenceDecs_decodeSync_bmi2', 'sequenceDecs_decodeSync_56_bmi2', 'sequenceDecs_decodeSync_safe_bmi2'],
  'zstd/seqdec_arm64.s':['sequenceDecs_decode_arm64', 'sequenceDecs_decode_56_arm64', 'sequenceDecs_executeSimple_arm64', 'sequenceDecs_executeSimple_safe_arm64', 'sequenceDecs_decodeSync_arm64', 'sequenceDecs_decodeSync_56_arm64', 'sequenceDecs_decodeSync_safe_arm64'],
  'zstd/internal/xxhash/xxhash_amd64.s':['Sum64', 'writeBlocks'],
  'zstd/internal/xxhash/xxhash_arm64.s':['Sum64', 'writeBlocks'],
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
print('functions:',sum(map(len,PROVED.values())),'proved, and',sum(map(len,OTHERS.values())),'without a proof:',*(f'{n} ({", ".join(fns)})' for n,fns in OTHERS.items()))

THEOREMS=[f'Zstd.{a}.{F["theorem"]}' for F in gen.FUNCS.values() for a in('AMD64','ARM64')]
for p,_,fs in os.walk('Zstd'):
    for f in fs:
        if f.endswith('.lean') and re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|skipKernelTC)\b',open(os.path.join(p,f)).read()): die('not allowed in a proof:',os.path.join(p,f))
r=subprocess.run(['lake','build','Zstd','VerifiedGarbage.TCB.X86_64.Print','VerifiedGarbage.TCB.AArch64.Encode'],capture_output=True,text=True); out=r.stdout+r.stderr
if r.returncode:
    # A signal, as when memory runs out, leaves no error to print.
    print('\n'.join(re.findall(r'^error: .*(?:\n(?!\S+ \[|\w+: ).*){0,20}',out,re.M))[:8000] or out[-2000:])
    die(f'lake build, exit status {r.returncode}. If the assembly has changed, the proofs about what changed need repair')
ax=dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]",out))
for t in THEOREMS:
    if t not in ax: die('no report of the axioms of',t)
    if set(re.split(r',\s*',ax[t]))-{'propext','Classical.choice','Quot.sound'}: die(t,'depends on',ax[t])
mods=sorted(os.path.join(p,f)[:-5].replace(os.sep,'.') for p,_,fs in os.walk('Zstd') for f in fs if f.endswith('.lean'))
# One process for each, so that memory does not add up.
with concurrent.futures.ThreadPoolExecutor(min(4,len(os.sched_getaffinity(0)))) as ex:
    for m,r in zip(mods,ex.map(lambda m:subprocess.run(['lake','env','leanchecker',m],capture_output=True,text=True),mods)):
        if r.returncode: ex.shutdown(cancel_futures=True); die('leanchecker:',m,(r.stdout+r.stderr)[-4000:])
print(f'proofs: Lean accepts all {len(THEOREMS)} theorems, and leanchecker all {len(mods)} modules')

with tempfile.TemporaryDirectory() as T:
    L={}
    for d in('Amd64','Arm64'):
        r=subprocess.run(['lake','env','lean',f'check/Dump{d}.lean'],capture_output=True,text=True)
        if r.returncode: die(f'Dump{d}.lean',r.stdout[-2000:]+r.stderr[-2000:])
        for part in re.split(r'^== ',r.stdout,flags=re.M)[1:]: n,_,b=part.partition('\n'); L[d.lower(),n]=match.listing(b)
    for arch,pkg in sorted({(a,p) for a,p,_,_ in FUNCS}):
        bin=f'{T}/{arch}.test'; subprocess.run(['go','test','-c','-o',bin,'./'+pkg],cwd='..',env=dict(os.environ,GOARCH=arch,GOOS='linux',CGO_ENABLED='0'),check=True)
        nm=subprocess.run(['go','tool','nm',bin],capture_output=True,text=True,check=True).stdout
        # The variables of the package, and what makes the stack grow.
        syms={m[2]:int(m[1],16) for m in re.finditer(rf'^ *([0-9a-f]+) \w (?:{re.escape(MODULE+pkg)}\.(\w+))$',nm,re.M)}|{m[2]:int(m[1],16) for m in re.finditer(r'^ *([0-9a-f]+) \w (runtime\.morestack_noctxt)(?:\.abi0)?$',nm,re.M)}
        A=dict(amd64=match.Amd64,arm64=match.Arm64)[arch]
        for a,p,fn,frame in FUNCS:
            if (a,p)!=(arch,pkg): continue
            code=subprocess.run([A.objdump,'-d',f'--disassemble={MODULE}{pkg}.{fn}.abi0',bin],capture_output=True,text=True,check=True).stdout
            try: l,n=match.match(A,L[arch,f'{os.path.basename(pkg)}.{fn}'],code,frame,syms)
            except match.Mismatch as e: die(arch,fn,'is not the proved listing:',*e.args)
            print(f'machine code: {arch} {fn}, {l} labels and {n} instructions, with padding, agree')
print('ok')
