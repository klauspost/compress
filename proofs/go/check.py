#!/usr/bin/env python3
"""Checks that zstd's Go code around buildDtable_asm keeps the promises that the proof of the assembly assumes. See README.md.

  check.py              everything but the proofs of the assembly itself: proofs/check/check.py checks those, and then runs this
  check.py --mistakes   then plants mistakes in the Go code around the call: Lean must reject each
  check.py --all-mistakes   also those in readNCount: about half an hour each

GO2LEAN=dir uses that checkout of go2lean instead of the pinned commit. LEAN_NUM_THREADS and GOMAXPROCS limit the threads."""
import os,re,shutil,subprocess,sys,time
sys.dont_write_bytecode=True
HERE=os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE)
ZSTD=os.path.join(HERE,'../../zstd'); PROOFS=os.path.join(HERE,'..')
REPO='https://github.com/lizthegrey/go2lean'; COMMIT='7541a399f9e514d231512139892bb941705d7429'
STD=['propext','Classical.choice','Quot.sound']; TRUST='zstdgo.fseDecoder.fillDtable.trusted'
AXIOMS={'zstdgo.fseDecoder.readAndBuild.correct':STD+[TRUST],'zstdgo.fillDtable_possible':STD,'zstdgo.fillDtable_amd64':STD,'zstdgo.fillDtable_arm64':STD}
MODULES=['Bridge.Spec','Bridge.Call','Bridge.Asm','Bridge.Fill','zstdgo.zstdgo_gen','zstdgo.zstdgo_proofs','zstdgo.lemmas','zstdgo.main','zstdgo.join','All']
def die(*a): print('FAIL:',*a); sys.exit(1)
def run(*a,**k): return subprocess.run(a,capture_output=True,text=True,errors='replace',**k)
def must(what,*a,**k):
    r=run(*a,**k)
    if r.returncode: die(what+':',(r.stdout+r.stderr)[-4000:])
    return r.stdout+r.stderr
def go2lean():
    os.makedirs('.lake',exist_ok=True); L='.lake/go2lean'
    if d:=os.environ.get('GO2LEAN'):
        if os.path.islink(L): os.unlink(L)
        elif os.path.exists(L): shutil.rmtree(L)
        os.symlink(os.path.abspath(d),L)
        rev=must('go2lean','git','-C',d,'rev-parse','HEAD').strip(); mod=' with local changes' if must('go2lean','git','-C',d,'status','--porcelain','-uno').strip() else ''
        print(f'go2lean: {rev[:12]}{mod}, from GO2LEAN')
    else:
        g=lambda *a:must('cannot fetch go2lean','git','-C',L,*a).strip()
        if os.path.islink(L) or not os.path.isdir(L+'/.git') or g('rev-parse','HEAD')!=COMMIT or g('status','--porcelain','-uno'):
            if os.path.islink(L): os.unlink(L)
            shutil.rmtree(L,ignore_errors=True); os.makedirs(L); g('init','-q'); g('fetch','-q','--depth=1',REPO,COMMIT); g('-c','advice.detachedHead=false','checkout','-q','FETCH_HEAD')
        print('go2lean:',COMMIT[:12])
    must('go2lean','go','build','-o',os.path.join(HERE,'.lake/go2lean.bin'),'./cmd/go2lean',cwd=L,env=dict(os.environ,GOTOOLCHAIN='auto'))
def generate():
    # gen adds proofs that it guesses for the functions that main.lean and join.lean prove: put the file back.
    p='zstdgo/zstdgo_proofs.lean'; t=open(p).read()
    try: must('go2lean gen','.lake/go2lean.bin','gen','./zstdgo')
    finally: open(p,'w').write(t)
def build(*m): return run('lake','build',*(m or ['Verify']))

if not os.path.exists(PROOFS+'/Zstd/Fse/Code.lean') or not os.path.isdir(PROOFS+'/.lake/verified-garbage'): die('run proofs/check/check.py once: it makes the listings and fetches the models')
go2lean()
print(must('annotate.py',sys.executable,'-I','annotate.py',ZSTD,'-v').strip())
generate(); t=time.time(); r=build()
if r.returncode: die('Lean:',(r.stdout+r.stderr)[-6000:])
print(f'proofs: Lean accepts all of them ({time.time()-t:.0f} s)')
for m in MODULES:
    s=open(m.replace('.','/')+'.lean').read()
    if x:=re.search(r'\b(sorry|native_decide|skipKernelTC)\b|^\s*axiom\b',s,re.M):
        if m!='zstdgo.zstdgo_gen' or s.count('\naxiom ')!=1 or re.search(r'\b(sorry|native_decide|skipKernelTC)\b',s): die(m,'has',x.group(0).strip())
out=must('All.lean','lake','env','lean','All.lean')
got={n:[a.strip() for a in x.split(',')] for n,x in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out)}
if {n:sorted(a if '.' not in a or a in STD or a.startswith('zstdgo.') else 'zstdgo.'+a for a in x) for n,x in got.items()}!={n:sorted(a) for n,a in AXIOMS.items()}: die('axioms:',out)
print('axioms: the three standard ones, and the contract of fillDtable')
for m in MODULES: must('leanchecker '+m,'lake','env','leanchecker',m)
print(f'leanchecker: accepts all {len(MODULES)} modules')

# name: (file, the Go code, what is there instead, the module that must fail, what Lean must say is open there)
MISTAKES={
 'buildDtable does not check the number of symbols':('fse.go','	if int(s.symbolLen) > len(ext) {\n		return fmt.Errorf("symbolLen (%d) too big", s.symbolLen)\n	}\n	if err := s.fill','	if err := s.fill','zstdgo.join',r'symbolLen\.toNat ≤ 53$'),
 'another log for the assembly than the one that was checked':('fse.go','	if err := s.fillDtable(ext)','	s.actualTableLog = 9\n	if err := s.fillDtable(ext)','zstdgo.join',r'^valid .*actualTableLog := 9'),
 'nothing says that the table has room':('fse.go','full(*ext) && len(s.dt) == 512 && valid','full(*ext) && valid','zstdgo.join',r'dt\.data\.size = 512$'),
 'readNCount does not promise a valid description':('fse.go','//lean:ensures result == nil ==> valid(s.norm, s.symbolLen, s.actualTableLog)\n','','zstdgo.join',r'valid .*norm .*symbolLen .*actualTableLog$'),
}
SLOW={
 'the copy of a short input has 3 bytes, so the calls never end':('fse.go','var buf [4]byte','var buf [3]byte','zstdgo.main',r'^False$'),
 'readNCount reads 4 bytes where 3 are left':('fse.go','r-int(bitCount>>3) >= 4 {\n				b.adv','r-int(bitCount>>3) >= 3 {\n				b.adv','zstdgo.main',r'4 ≤ .*b\.data\.size - .*off\.toInt$'),
 'readNCount does not check the sum':('fse.go','	if gotTotal != 1<<s.actualTableLog {\n		return fmt.Errorf("corruption detected (total %d != %d)", gotTotal, 1<<s.actualTableLog)\n	}\n','','zstdgo.main',r'valid .*norm .*'),
 'readNCount does not check the number of symbols':('fse.go','	if s.symbolLen > maxSymbol+1 {\n		return fmt.Errorf("symbolLen (%d) too big", s.symbolLen)\n	}\n','','zstdgo.main',r'toNat ≤ 53$'),
}
if '--mistakes' in sys.argv or '--all-mistakes' in sys.argv:
    bad=0; open('.lake/mistake.log','w').close()
    try:
        for n,(f,a,b,m,w) in {**MISTAKES,**(SLOW if '--all-mistakes' in sys.argv else {})}.items():
            p='zstdgo/'+f; s=open(p).read()
            if s.count(a)!=1: die('no place for the mistake:',n)
            open(p,'w').write(s.replace(a,b))
            try:
                generate(); r=build(m); o=r.stdout+r.stderr
                goals=re.findall(r'^⊢ (.*(?:\n[ ]+.*)*)',o,re.M)  # a goal can go on, indented, on the next lines
                ok=r.returncode and any(re.search(w,re.sub(r'\s+',' ',g)) for g in goals) and re.search(r'error: '+re.escape(m.replace('.','/'))+r'\.lean',o) and not re.search(r'error: \S*(zstdgo_gen|zstdgo_proofs|lemmas)\.lean',o)
                print('mistake','caught:' if ok else 'MISSED:',n,'\n   open:','; '.join(sorted({re.sub(r'\s+',' ',g)[:110] for g in goals})[:3])); bad+=not ok
                if not ok: print(o[-1500:])
                open('.lake/mistake.log','a').write(f'== {n}\n{o}\n')
            finally: open(p,'w').write(s)
    finally: generate()
    if bad: die(bad,'mistakes were not caught')
print('ok')
