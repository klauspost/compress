#!/usr/bin/env python3
"""Checks that the Go code around some of the assembly keeps the promises that the proofs of the assembly assume. See README.md.

  check.py              everything but the proofs of the assembly itself: proofs/check/check.py checks those, and runs this too
  check.py STAGE        only that stage: fetch, model, proofs or report
  check.py --mistakes   then plants mistakes in the Go code around the call: Lean must reject each
  check.py --all-mistakes   also those in readNCount: about half an hour each

GO2LEAN=dir uses that checkout of go2lean instead of the pinned commit. LEAN_NUM_THREADS and GOMAXPROCS limit the threads."""
import concurrent.futures,glob,os,re,shutil,subprocess,sys,tempfile
sys.dont_write_bytecode=True; sys.stdout.reconfigure(line_buffering=True)
HERE=os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE)
PROOFS=os.path.join(HERE,'..'); sys.path.insert(0,PROOFS+'/check')
import gaps
REPO='https://github.com/lizthegrey/go2lean'; COMMIT='61e00232afcffdd2240deb06ed24b7e70eba29cc'
STD=['propext','Classical.choice','Quot.sound']
# What go2lean takes as given: the contracts of the functions that are //lean:trusted.
TRUSTED={'zstdgo':['fseDecoder.fillDtable'],'huffgo':['load32','load64','Decoder.decompress4X8bit']+[f'Decoder.decompress{n}x_{b}main_loop_asm' for n in '14' for b in ('4b_','8b_','')]+['Scratch.fseWeights'],'fsego':['load64'],'decgo':['load32','load64','sequenceDecs.decodeAsm','executeSimpleAsm','sequenceDecs.decodeSyncAsm'],'encgo':['encodeSeqsChunk'],'fencgo':[],'treego':[],'streamgo':['store64']}
PACKAGES=list(TRUSTED)
# The ones that stand for the assembly, which Bridge/Trusted.lean proves from the theorems about it.
ASM=[f'{p}.{t}' for p in PACKAGES for t in TRUSTED[p] if t not in ('load32','load64','store64','Decoder.decompress4X8bit','Scratch.fseWeights')]
def of(p,*xs): return STD+[f'{p}.{t}.trusted' for t in TRUSTED[p] if any(x in t for x in xs)]
AXIOMS={**{a+'.contract':STD for a in ASM},**{'zstdgo.'+n:STD for n in ('fillDtable_possible','fillDtable_amd64','fillDtable_arm64')},**{'huffgo.'+n:STD for n in ('loop_amd64','loop_arm64','loop4_possible','loop4_amd64','loop4_arm64')},**{'decgo.'+n:STD for n in ('decode_amd64','decode_arm64','execute_amd64','execute_arm64','executes','decodeSync_amd64','decodeSync_arm64')},**{'encgo.'+n:STD for n in ('encode_amd64','encode_arm64')},'huffgo.loop_possible':STD[:2],
 'zstdgo.fseDecoder.readAndBuild.correct':of('zstdgo','fillDtable'),'huffgo.Decoder.Decompress1X.correct':of('huffgo','load','decompress1'),'huffgo.Decoder.Decompress4X.correct':of('huffgo','load','decompress4'),
 'decgo.sequenceDecs.decode.correct':of('decgo','decodeAsm'),'decgo.sequenceDecs.executeSimple.correct':of('decgo','execute'),
 'decgo.sequenceDecs.decodeSyncSimple.correct':of('decgo','decodeSync'),'encgo.encodeSeqs.correct':of('encgo','encode'),'encgo.fseEncoder.buildCTable.correct':STD,'Zstd.Enc.fits_of':STD[:2],
 'zstdgo.meanings.correct':STD,'zstdgo.fseDecoder.rle.correct':STD,'zstdgo.predefined.correct':of('zstdgo','fillDtable'),'huffgo.ReadTable.correct':of('huffgo','fseWeights'),'huffgo.Scratch.fseWeights.contract':of('fsego','load64'),'fsego.Decompress.correct':of('fsego','load64'),'decgo.sequenceDecs.initialize.correct':of('decgo','load32'),'decgo.bitReader.init.correct':of('decgo','load'),
 'fencgo.Compress.correct':STD,"fencgo.huffTable.appendHeader'.correct":STD,'Zstd.Written.readBack':STD,'treego.Scratch.buildCTableLog.correct':STD,'streamgo.Scratch.compress1xDo.correct':of('streamgo','store'),'streamgo.Scratch.compress4X.correct':of('streamgo','store')}
MODULES=['Bridge.'+m for m in ('Tac','Slice','Mem','Bytes','Spec','Call','Asm','Fill','HuffSpec','HuffLoop','Huff1','HuffLoop4','Huff4','DecSpec','DecFacts','Dec','ExeSpec','ExeFacts','Exe','SyncSpec','SyncFacts','Sync','EncSpec','EncFacts','Enc','Num','CodeSpec','CodeFacts','FitFacts','StartSpec','StartFacts','TableFacts','WeightSpec','WeightFacts','InputSpec','InputFacts','InputTest','Load','NumInt','Split','Step','StreamFacts','TurnsFacts','SpreadFacts','BackFacts','WeightTake','WeightRead','WeightInput','WrittenSpec','WrittenFacts','WrittenTable','WrittenCount','WrittenShare','WrittenBits','WrittenStream','WrittenState','TreeSpec','TreeFacts','HeightFacts','ValueFacts','SortFacts','TreeNode','TreeState','TreeLoops','HeightLoops','CodeLoops','Part','CodedSpec','CodedFacts','StreamLoops','Trusted')]+['zstdgo.'+m for m in ('zstdgo_gen','zstdgo_proofs','lemmas','count','lemmasn','main','join','lemmast','tables')]+\
 ['huffgo.'+m for m in ('huffgo_gen','lemmas','main','dec','lemmas4','main4','dec4','lemmast','lemmasr','table','readtable','weights')]+['fsego.'+m for m in ('fsego_gen','lemmas','lemmasn','ncount','table','lemmasb','reader','stream','lemmasd','decompress','lemmasw','main')]+['decgo.'+m for m in ('decgo_gen','lemmas','decode','lemmasx','execute','lemmasy','sync','lemmasi','start')]+['encgo.'+m for m in ('encgo_gen','lemmas','main','lemmasc','lemmasd','close','ctable')]+['fencgo.'+m for m in ('fencgo_gen','lemmasb','writer','lemmass','state','lemmasc','lemmasf','lemmasg','compress','lemmast','table','lemmasw','count','lemmash','share','lemmasm','main','lemmask','header')]+['treego.'+m for m in ('treego_gen','nodes','lemmass','sort','lemmasu','lemmasv','height','lemmasw','lemmast','tree')]+['streamgo.'+m for m in ('streamgo_gen','lemmas','lemmasx','stream','lemmas4','four')]+['All']
def die(*a): print('FAIL:',*a); sys.exit(1)
def run(*a,**k): return subprocess.run(a,capture_output=True,text=True,errors='replace',**k)
def must(what,*a,**k):
    r=run(*a,**k)
    if r.returncode: die(what+':',(r.stdout+r.stderr)[-4000:])
    return r.stdout+r.stderr
def fetch():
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
            # This leaves what Lean has built, and Lake builds again only what is out of date.
            os.makedirs(L,exist_ok=True); g('init','-q'); g('fetch','-q','--depth=1',REPO,COMMIT); g('-c','advice.detachedHead=false','checkout','-q','-f','FETCH_HEAD'); g('clean','-qfd')
        print('fetched: go2lean at',COMMIT[:12])
    must('go2lean','go','build','-o',os.path.join(HERE,'.lake/go2lean.bin'),'./cmd/go2lean',cwd=L,env=dict(os.environ,GOTOOLCHAIN='auto'))
def generate(*dirs):
    # gen adds proofs that it guesses for the functions that are proved elsewhere: put the files back, and do without the one that has only those.
    keep={p:open(p).read() for p in ('zstdgo/zstdgo_proofs.lean','lakefile.toml')}
    try: must('go2lean gen','.lake/go2lean.bin','gen',*('./'+d for d in dirs))
    finally:
        for p,t in keep.items(): open(p,'w').write(t)
        for q in (f'{p}/{p}_proofs.lean' for p in PACKAGES if p!='zstdgo'):
            if os.path.exists(q): os.unlink(q)
def build(*m): return run('lake','build',*(m or ['Verify']))

def model():
    must('annotate.py',sys.executable,'-I','annotate.py'); generate(*PACKAGES)
    print('model: up to date with the Go code')
def proofs():
    r=build(); out=r.stdout+r.stderr
    if r.returncode:
        # A signal, as when memory runs out, leaves no error to print.
        print('\n'.join(re.findall(r'^error: .*(?:\n(?!\S+ \[|\w+: ).*){0,20}',out,re.M))[:8000] or out[-2000:])
        die(f'lake build, exit status {r.returncode}. If the Go code has changed, the proofs about what changed need repair')
    if g:=gaps.warned(out): die('a proof has a gap:','\n'.join(g))
    for m in MODULES:
        s=open(m.replace('.','/')+'.lean').read()
        if x:=re.search(r'\b(sorry|sorryAx|admit|native_decide|skipKernelTC)\b|^\s*axiom\b',s,re.M):
            if not m.endswith('_gen') or s.count('\naxiom ')!=len(TRUSTED[m.split('.')[0]]) or re.search(r'\b(sorry|sorryAx|admit|native_decide|skipKernelTC)\b',s): die(m,'has',x.group(0).strip())
    kind=lambda n:'contract' if n.endswith('.contract') else 'spec' if n.endswith('.correct') else ''
    n,out=gaps.audit(MODULES,STD+[f'{p}.{t}.trusted' for p in PACKAGES for t in TRUSTED[p]],{n:(kind(n),a,[],0) for n,a in AXIOMS.items()})
    if not n: die('axioms:',out[:4000])
    with concurrent.futures.ThreadPoolExecutor(min(4,os.cpu_count() or 1)) as ex:
        for m,r in zip(MODULES,ex.map(lambda m:run('lake','env','leanchecker',m),MODULES)):
            if r.returncode: ex.shutdown(cancel_futures=True); die('leanchecker '+m,(r.stdout+r.stderr)[-4000:])
    print(f'proofs: Lean accepts all {len(AXIOMS)} theorems about the Go code and the {n} declarations that they are made of, and leanchecker all {len(MODULES)} modules')
def report():
    for n,x in AXIOMS.items():
        if not n.endswith('.correct'): continue
        ts=[a[:-len('.trusted')] for a in x if a.endswith('.trusted')]
        names=lambda w,asm:w.join(t.rsplit('.',1)[1] for t in ts if (t in ASM)==asm)
        ifs=[f'a call of {names(" or ",True)} is a run of its machine code']*bool(names('',True))+[f'the contract of {names(" and ",False)} holds']*bool(names('',False))
        print('Go code: '+n.split('.',1)[1][:-len('.correct')].rstrip("'")+', if '*bool(ifs)+' and '.join(ifs))
STAGES=dict(fetch=fetch,model=model,proofs=proofs,report=report)

if not os.path.exists(PROOFS+'/Zstd/Fse/Code.lean') and 'fetch' not in sys.argv or not os.path.isdir(PROOFS+'/.lake/verified-garbage'): die('run proofs/check/check.py once: it makes the listings and fetches the models')
if sys.argv[1:] and sys.argv[1] in STAGES: STAGES[sys.argv[1]](); sys.exit()
for f in STAGES.values(): f()

# name: (file, the Go code or a contract, what is there instead, the module that must fail, what Lean must say is open there)
MISTAKES={
 'buildDtable does not check the number of symbols':('zstdgo/fse.go','	if int(s.symbolLen) > len(ext) {\n		return fmt.Errorf("symbolLen (%d) too big", s.symbolLen)\n	}\n	if err := s.fill','	if err := s.fill','zstdgo.join',r'symbolLen\.toNat ≤ 53$'),
 'another log for the assembly than the one that was checked':('zstdgo/fse.go','	if err := s.fillDtable(ext)','	s.actualTableLog = 9\n	if err := s.fillDtable(ext)','zstdgo.join',r'^valid .*actualTableLog := 9'),
 'nothing says that the table has room':('zstdgo/fse.go','full(*ext) && len(s.dt) == 512 && valid','full(*ext) && valid','zstdgo.join',r'dt\.data\.size = 512$'),
 'readNCount does not promise a valid description':('zstdgo/fse.go','//lean:ensures result == nil ==> valid(s.norm, s.symbolLen, s.actualTableLog)\n','//lean:ensures result == nil ==> valid(s.norm, s.symbolLen, 9)\n','zstdgo.join',r'valid .*norm .*symbolLen .*actualTableLog$'),
 'Decompress1X does not prepare the reader for the assembly':('huffgo/decompress.go','		br.prepareForAsm()\n','','huffgo.dec',r'^full '),
 'Decompress1X calls the assembly near the end of the stream':('huffgo/decompress.go','>= 16 && br.canUseAsm()','>= 16','huffgo.dec',r'^8 ≤ .*off\.toNat$'),
 'Decompress1X takes the loop for 4 bits when codes have 5':('huffgo/decompress.go','		if d.actualTableLog <= 4','		if d.actualTableLog <= 5','huffgo.dec',r'actualTableLog\.toNat ≤ 4$'),
 'Decompress1X writes one byte more than there is room for':('huffgo/decompress.go','len(dst) >= maxD','len(dst) > maxD','huffgo.dec',r'^bad src ∨ nothing d src room$'),
 'Decompress1X reads the same bits again':('huffgo/decompress.go','		br.advance(nBits)\n','','huffgo.dec',r'^going d src '),
 'Decompress4X does not prepare the readers for the assembly':('huffgo/decompress.go','			br[i].prepareForAsm()\n','			_ = i\n','huffgo.dec4',r'^prepared4 '),
 'Decompress4X does not look whether the last stream is long enough for the assembly':('huffgo/decompress.go',' && br[3].canUseAsm()','','huffgo.dec4',r'^prepared4 '),
 'Decompress4X lets the assembly write past the end of a stream\'s output':('huffgo/decompress.go','limit := dstEvery - nSyms - 2','limit := dstEvery','huffgo.dec4',r'^asked4 '),
 'Decompress4X takes the loop for 4 bits when codes have 5':('huffgo/decompress.go','	if d.actualTableLog <= 4 {\n		nSyms','	if d.actualTableLog <= 5 {\n		nSyms','huffgo.dec4',r'actualTableLog\.toNat ≤ 4$'),
 'Decompress4X goes on in the wrong place after the assembly':('huffgo/decompress.go','base = decoded / 4','base = decoded / 2','huffgo.dec4',r'^mid4 '),
 'Decompress4X writes one byte more than there is room for':('huffgo/decompress.go','offset >= endsAt','offset > endsAt','huffgo.dec4',r'\.data\.size$'),
 'Decompress4X takes a last stream of no bytes':('huffgo/decompress.go','start+length >= len(src)','start+length > len(src)','huffgo.dec4',r'^split4 '),
 'restoreFromAsm counts too few bits for the bytes below the stream':('huffgo/bitreader.go','uint(-off) * 8','uint(-off) * 4','huffgo.main4',r'-conv b\.off\) \* 4\)\.toNat'),
 'fill puts bytes where there is no space yet':('huffgo/bitreader.go','b.bitsRead < 32','b.bitsRead < 40','huffgo.main',r'^c ≥ 40 .*c := ↑b\.bitsRead\.toNat$'),
 'the stream starts one bit too high':('huffgo/bitreader.go','8 - uint8(highBit32','7 - uint8(highBit32','huffgo.main',r'^started '),
 'decode takes a function that fills the reader once when a sequence can need 57 bits':('decgo/decode.go','<= 56','<= 57','decgo.decode',r'^few '),
 'decode does not start the size at 0':('decgo/decode.go','	s.seqSize = 0\n','','decgo.decode',r'^s\.seqSize\.toInt = 0$'),
 'decode does not count the literals that are left':('decgo/decode.go','	s.seqSize += litRemain\n','','decgo.decode',r'^done'),
 'decode takes a block that is one byte too large':('decgo/decode.go','s.seqSize > maxBlockSize','s.seqSize > maxBlockSize+1','decgo.decode',r'^done'),
 'decode does not look whether all bits are used':('decgo/decode.go','	return s.br.close()\n','	_ = s.br.close()\n	return nil\n','decgo.decode',r'^done'),
 'decode looks for the bad sequence one too far':('decgo/decode.go','len(seqs) - iteration - 1','len(seqs) - iteration','decgo.decode',r'^\(.*\)\.toInt < .*\.data\.size$'),
 'executeSimple does not grow an output that is one byte too small':('decgo/execute.go','> s.outCap {','> s.outCap+1 {','decgo.execute',r'seqSize\.toInt ≤ s\.outCap\.toInt$'),
 'executeSimple forgets the slack that the output needs':('decgo/execute.go','s.outCap < len(out)+compressedBlockOverAlloc','s.outCap < len(out)','decgo.execute',r'^slack '),
 'executeSimple forgets the slack that the literals need':('decgo/execute.go','s.litCap < len(s.literals)+compressedBlockOverAlloc','s.litCap < len(s.literals)','decgo.execute',r'\+ 32 ≤ s\.litCap\.toInt$'),
 'executeSimple puts the last literals where the output began':('decgo/execute.go','	t = outPosition\n','','decgo.execute',r'^whole '),
 'executeSimple copies all literals at the end':('decgo/execute.go','s.literals[litPosition:]','s.literals[0*litPosition:]','decgo.execute',r'^whole '),
 'decode changes the window':('decgo/decode.go','\ts.seqSize += litRemain\n','\ts.seqSize += litRemain\n\ts.windowSize = 0\n','decgo.decode',r'^done'),
 'executeSimple changes the repeated offsets':('decgo/execute.go','\ts.out = out\n','\ts.out = out\n\ts.prevOffset = [3]int{1, 4, 8}\n','decgo.execute',r'^kept '),
 'decodeSync forgets the slack that the output needs':('decgo/sync.go','< maxBlockSize+compressedBlockOverAlloc','< maxBlockSize','decgo.sync',r'^¬.* - s\.out\.len < min s\.windowSize 131072 \+ 32$'),
 'decodeSync forgets the slack for the last block of a frame':('decgo/sync.go','outCap-len(s.out)-compressedBlockOverAlloc < min','outCap-len(s.out) < min','decgo.sync',r'^¬.* - s\.out\.len - 32 < min '),
 'decodeSync forgets the slack that the literals need':('decgo/sync.go','s.litCap < len(s.literals)+compressedBlockOverAlloc','s.litCap < len(s.literals)','decgo.sync',r'^¬s\.litCap < s\.literals\.len \+ 32$'),
 'decodeSync does not add the dictionary to the window':('decgo/sync.go','		windowSize += len(s.dict)\n','','decgo.sync',r'^(written|rejected) '),
 'decodeSync does not give the dictionary to the assembly':('decgo/sync.go','		hist = s.dict\n','','decgo.sync',r'^(written|rejected) '),
 'decodeSync takes a dictionary when there is history':('decgo/sync.go','len(hist) == 0 && len(s.out)','len(s.out)','decgo.sync',r'^hist\.len = 0$'),
 'decodeSync takes the slack away when it caps the output':('decgo/sync.go','			maxOut += compressedBlockOverAlloc\n','			maxOut += 0 * compressedBlockOverAlloc\n','decgo.sync',r'^(written|rejected) '),
 'decodeSync does not start the size at 0':('decgo/sync.go','	s.seqSize = 0\n','','decgo.sync',r'^s\.seqSize\.toInt = 0$'),
 'decodeSync takes a function that fills the reader once when a sequence can need 57 bits':('decgo/sync.go','actualTableLog <= 56','actualTableLog <= 57','decgo.sync',r'^few '),
 'decodeSync does not look whether all bits are used':('decgo/sync.go','	err := s.br.close()\n','	_ = s.br.close()\n	var err error\n','decgo.sync',r'bitsRead\.toNat = 64$|^written '),
 'decodeSync forgets the limit of the output':('decgo/sync.go','	if s.limitToCap && s.seqSize > s.outputLimit {\n','	if false && s.limitToCap && s.seqSize > s.outputLimit {\n','decgo.sync',r'^written '),
 'decodeSync adds all literals at the end':('decgo/sync.go','s.literals[litPosition:]','s.literals[0*litPosition:]','decgo.sync',r'^written '),
 'decodeSync changes the window':('decgo/sync.go','\ts.seqSize += litRemain\n','\ts.seqSize += litRemain\n\ts.windowSize++\n','decgo.sync',r'^written '),
 'decodeSync goes on where the assembly has no room for a block':('decgo/sync.go','if s.maxSyncLen == 0 && s.outCap-len(s.out) < maxBlockSize {','if s.maxSyncLen == 0 && s.outCap-len(s.out) < maxBlockSize-1 {','decgo.sync',r'^rejected '),
 'encode counts 11 bytes for a sequence':('encgo/encode.go','const seqMaxBytes = 12','const seqMaxBytes = 11','encgo.main',r'\* 11 \+ 16\)'),
 'encode forgets the 16 bytes that the assembly may write behind a sequence':('encgo/encode.go','(len(buf) - w.pos - 16) / seqMaxBytes','(len(buf) - w.pos) / seqMaxBytes','encgo.main',r'\(buf\.len - w_\d+\.pos\) / 12'),
 'encode makes room for one sequence too few':('encgo/encode.go','(seq+1)*seqMaxBytes+16)','seq*seqMaxBytes+16)','encgo.main',r'12 \* \(seq_\d+\.toInt \+ 1\) \+ 16 ≤ .*data\.size$'),
 'encode loses what is written when the output grows':('encgo/encode.go','grow(buf[:w.pos]','grow(buf[:0]','encgo.main',r'^wrote seqs seq_\d+ last '),
 'encode goes back past the first sequence':('encgo/encode.go','max(seq-n, -1)','seq - n','encgo.main',r'^-1 ≤ \(seq_\d+ - '),
 'encode skips a sequence between two calls':('encgo/encode.go','		seq = stop\n','		seq = max(stop-1, -1)\n','encgo.main',r'^wrote seqs '),
 'encode mixes up two states':('encgo/encode.go','w, ofState, mlState, llState = encodeSeqsChunk','w, mlState, ofState, llState = encodeSeqsChunk','encgo.main',r'^wrote seqs '),
 'the lengths of matches begin at 34 where they are 35':('zstdgo/tables.go','fillBase(tmp[32:], 35,','fillBase(tmp[32:], 34,','zstdgo.tables',r'^means '),
 'a code for literal lengths has one extra bit too few':('zstdgo/tables.go','3, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)\n	return tmp\n}\n\n//lean:ensures means(2','3, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16)\n	return tmp\n}\n\n//lean:ensures means(2','zstdgo.tables',r'^means '),
 'a predefined table has two probabilities the wrong way round':('zstdgo/tables.go','			1, 4, 3, 2,','			1, 3, 4, 2,','zstdgo.tables',r'^standard '),
 'setRLE keeps the old table log':('zstdgo/tables.go','	s.actualTableLog = 0\n','','zstdgo.tables',r'^only '),
 'setRLE keeps the old maxBits':('zstdgo/tables.go','	s.maxBits = symbol.addBits()\n','','zstdgo.tables',r'^only '),
 'ReadTable takes a code of 12 bits':('huffgo/table.go','rankStats[tableLogMax+1]|','','huffgo.readtable',r'^ranked '),
 'ReadTable does not look whether the last weight fills the table':('huffgo/table.go','			if verif != rest {','			if false && verif != rest {','huffgo.readtable',r'^ranked '),
 'ReadTable takes a table without codes of the longest length':('huffgo/table.go','(rankStats[1] < 2) || ','','huffgo.readtable',r'^ranked '),
 'ReadTable does not count the last symbol':('huffgo/table.go','			rankStats[lastWeight]++\n','','huffgo.readtable',r'^ranked '),
 'ReadTable gives codes one bit too many':('huffgo/table.go','uint16(s.actualTableLog+1-w)','uint16(s.actualTableLog+2-w)','huffgo.readtable',r'^laid '),
 'ReadTable gives every entry the symbol 0':('huffgo/table.go','(uint16(n) << 8)','(uint16(n) >> 8)','huffgo.readtable',r'^laid '),
 'ReadTable writes all symbols of a weight to the same entries':('huffgo/table.go','		rankStats[w] += length\n','','huffgo.readtable',r'^laid '),
 'ReadTable takes the two weights of a byte the wrong way round':('huffgo/table.go','			s.huffWeight[n] = v >> 4\n			s.huffWeight[n+1] = v & 15\n','			s.huffWeight[n] = v & 15\n			s.huffWeight[n+1] = v >> 4\n','huffgo.readtable',r'^halves '),
 'ReadTable says that the input goes on one byte too early':('huffgo/table.go','		s.symbolLen = uint16(oSize)\n		in = after(in, int(iSize))\n','		s.symbolLen = uint16(oSize)\n		in = after(in, int(iSize)-1)\n','huffgo.readtable',r'^taken '),
 'ReadTable refuses a table with two codes of the longest length':('huffgo/table.go','(rankStats[1] < 2)','(rankStats[1] < 3)','huffgo.readtable',r'^unfit '),
 'the reader of the sequences starts one bit too high':('decgo/start.go','8 - uint8(highBits','7 - uint8(highBits','decgo.start',r'^begins '),
 'fill leaves less than 32 bits':('decgo/start.go','b.bitsRead < 32','b.bitsRead < 40','decgo.start',r'^filled '),
 'fill loads 4 bytes where 3 are left':('decgo/start.go','b.cursor >= 4','b.cursor >= 3','decgo.start',r'^0 ≤ \(b.*cursor - 4\)\.toInt$'),
 'initialize does not fill the reader for each state':('decgo/start.go','	s.dt = slices.Clone(dt)\n	br.fill()\n','	s.dt = slices.Clone(dt)\n','decgo.start',r'^began '),
 'initialize reads the state for matches before that for offsets':('decgo/start.go','	if err := s.offsets.init(br); err != nil {\n		return errors.New("offsets:")\n	}\n	if err := s.matchLengths.init(br); err != nil {\n		return errors.New("matchLengths:")\n	}\n','	if err := s.matchLengths.init(br); err != nil {\n		return errors.New("matchLengths:")\n	}\n	if err := s.offsets.init(br); err != nil {\n		return errors.New("offsets:")\n	}\n','decgo.start',r'^started '),
 'initialize forgets the extra bits of the offsets':('decgo/start.go',' + s.offsets.fse.maxBits','','decgo.start',r'^good '),
 'buildCTable spreads the symbols with another step':('encgo/ctable.go','(tableSize >> 3) + 3','(tableSize >> 3) + 5','encgo.ctable',r'^steps '),
 'buildCTable puts all symbols of low probability in the last cell':('encgo/ctable.go','				s.ct.tableSymbol[highThreshold] = u\n				highThreshold--\n','				s.ct.tableSymbol[highThreshold] = u\n','encgo.ctable',r'^lows '),
 'buildCTable puts symbols in the cells of those of low probability':('encgo/ctable.go','for position > highThreshold {','for position > highThreshold+1 {','encgo.ctable',r'^(going|free|gone) '),
 'buildCTable makes each state one too high':('encgo/ctable.go','uint16(tsi + u)','uint16(tsi + u + 1)','encgo.ctable',r'^placed '),
 'buildCTable puts all states of a symbol in one place':('encgo/ctable.go','			cumul[v]++\n','','encgo.ctable',r'^placed '),
 'buildCTable is one off for a symbol with one cell':('encgo/ctable.go','deltaFindState = total - 1','deltaFindState = total','encgo.ctable',r'^entries '),
 'buildCTable takes the log of v and not of v-1':('encgo/ctable.go','highBit(uint32(v-1))','highBit(uint32(v))','encgo.ctable',r'^entries '),
 'the contract of buildDtable_asm asks for any description':('zstdgo/contracts.go','full(*ext) && asmOk(*s, *ext)\n//lean:ensures s != nil && result == nil','full(*ext) && full(*ext)\n//lean:ensures s != nil && result == nil','Bridge.Trusted',r'asmOk|\.Ok'),
 'the contract of the loop for 4 bits allows codes of 5':('huffgo/contracts.go','d.actualTableLog <= 4 && full(','d.actualTableLog <= 5 && full(','Bridge.Trusted',r'≤ .*Z\.n14\.log|≤ .*4'),
 'the contract of the loop for four streams allows codes of 12 bits':('huffgo/contracts.go','d.actualTableLog <= 11 && asked4(','d.actualTableLog <= 12 && asked4(','Bridge.Trusted',r'≤ .*Z\.n5\.log|≤ .*11'),
 'the contract of decode does not ask for few bits':('decgo/contracts.go','len(s.br.in) < 1<<45 && (lte56bits ==> few(*s))','len(s.br.in) < 1<<45 && (lte56bits ==> good(*s))','Bridge.Trusted',r'^few '),
 'the contract of executeSimple asks for 31 bytes behind the literals':('decgo/contracts.go','!useSafe ==> len(literals)+32 <=','!useSafe ==> len(literals)+31 <=','Bridge.Trusted',r'\+ 32 ≤'),
 'the contract of decodeSync asks for 31 bytes behind the literals':('decgo/contracts.go','(!useSafe ==> len(s.literals)+32 <=','(!useSafe ==> len(s.literals)+31 <=','Bridge.Trusted',r'\+ 32 ≤'),
 'the contract of encodeSeqs asks for one byte too few':('encgo/contracts.go','12*(seqIdx-stop)+16 <= len(buf)','12*(seqIdx-stop)+15 <= len(buf)','Bridge.Trusted',r'\+ 16 ≤'),
 'ReadTable takes compressed weights with a table log of 7':('huffgo/table.go','if in[0]&15+5 > 6 {','if in[0]&15+5 > 7 {','huffgo.readtable',r'^low6 |% 16 ≤ 1$'),
 'fse does not see that a state can need no bits':('fsego/fse.go','					s.zeroBits = true\n','					s.zeroBits = false\n','fsego.table',r'^small'),
 'fse gives the states of a symbol in the wrong order':('fsego/fse.go','symbolNext[symbol] = nextState + 1','symbolNext[symbol] = nextState','fsego.table',r'^built '),
 'fse starts the stream one bit too high':('fsego/reader.go','8 - uint8(highBits','7 - uint8(highBits','fsego.reader',r'^starts '),
 'fse fills 4 bytes where 3 are left':('fsego/reader.go','	if b.off > 4 {','	if b.off > 3 {','fsego.reader',r'.'),
 'fse forgets the last weight, which the other state has':('fsego/fse.go','			s.Out = append(s.Out, s2.final(s.decTable))\n			br.in = nil\n','			br.in = nil\n','fsego.decompress',r'^decoded '),
 'fse does not look whether the stream has the two first states':('fsego/fse.go','8*br.off < 2*uint(s.actualTableLog) {','8*br.off < uint(s.actualTableLog) {','fsego.decompress',r'^turning '),
 'appendHeader counts a weight that no table has':('fencgo/header.go','		s.fse.SetHistogram(hist)\n','		hist[31] = 1\n		huffMax = 31\n		s.fse.SetHistogram(hist)\n','fencgo.header',r'^gathered '),
 'appendHeader writes to the bytes that it got':('fencgo/header.go','	op := slices.Clone(dst)\n','	if len(dst) > 0 {\n		dst[0] = 0\n	}\n	op := slices.Clone(dst)\n','fencgo.header',r'.'),
 'appendHeader gives each weight one too low':('fencgo/header.go','bitsToWeight[n] = huffLog + 1 - n','bitsToWeight[n] = huffLog - n','fencgo.header',r'^converts '),
 'appendHeader leaves the spare half byte as it was':('fencgo/header.go','	s.huffWeight[maxSymbolValue] = 0\n','','fencgo.header',r'^packed '),
 'appendHeader takes compressed weights that are too long for the length byte':('fencgo/header.go','len(b) < int(symbolLen>>1)','len(b) < int(symbolLen)','fencgo.header',r'^headed '),
 'fse closes the stream without its mark':('fencgo/writer.go','	b.addBits16Clean(1, 1)\n','','fencgo.writer',r'^added '),
 'fse loses the last bits of the stream':('fencgo/writer.go','nbBytes := (b.nBits + 7) >> 3','nbBytes := b.nBits >> 3','fencgo.writer',r'< \(b\.nBits \+ 7\) >>> 3$'),
 'normalizeCount does not give out what is left':('fencgo/table.go','	s.norm[largest] += stillToDistribute\n','','fencgo.share',r'^shared '),
 'writeCount writes one byte too many':('fencgo/table.go','outP += (bitCount + 7) / 8','outP += (bitCount + 8) / 8','fencgo.count',r'^tabled '),
 'Compress turns the first two bytes of its input round':('fencgo/compress.go','	s.br = byteReader{b: slices.Clone(in)}\n','	s.br = byteReader{b: slices.Clone(in)}\n	s.br.b[0], s.br.b[1] = s.br.b[1], s.br.b[0]\n','fencgo.main',r'^.*br\.b|^eq '),
 'compress drops the header that it gets':('fencgo/compress.go','	c1.flush(bw, s.actualTableLog)\n','	c1.flush(bw, s.actualTableLog)\n	s.Out = nil\n','fencgo.compress',r'^unwritten '),
 'compress1xDo swaps two of each four symbols':('streamgo/stream.go','fourSymbols(cTable[tmp[3]], cTable[tmp[2]],','fourSymbols(cTable[tmp[2]], cTable[tmp[3]],','streamgo.stream',r'^writing '),
 'compress1xDo writes the symbols behind the last four too early':('streamgo/stream.go','bw.encSymbol(cTable, src[n+i-1])','bw.encSymbol(cTable, src[n+(len(src)&3)-i])','streamgo.stream',r'^ending '),
 'compress1xDo has no mark at the end of its stream':('streamgo/stream.go','	b.addBits16Clean(1, 1)\n','','streamgo.stream',r'^(closed|fencgo\.added) '),
 'compress1xDo does not leave room for a store of 8 bytes':('streamgo/stream.go','k := (len(buf) - w.pos - 8) / bytesPer4','k := (len(buf) - w.pos) / bytesPer4','streamgo.stream',r'buf\.data\.size - w'),
 'compress4X writes a wrong size of a stream':('streamgo/stream.go','byte(length >> 8)','byte(length >> 7)','streamgo.four',r'^quarters '),
 'compress4X takes a stream whose size does not fit in two bytes':('streamgo/stream.go','len(s.Out)-idx > math.MaxUint16','len(s.Out)-idx > math.MaxUint16+1','streamgo.four',r'^quarters '),
 'fse writes the last two states the wrong way round':('fencgo/compress.go','	c2.flush(bw, s.actualTableLog)\n	c1.flush(bw, s.actualTableLog)\n','	c1.flush(bw, s.actualTableLog)\n	c2.flush(bw, s.actualTableLog)\n','fencgo.compress',r'^(landed|coded) '),
 'huffSort gives each count to the next symbol':('treego/tree.go','makeNodeElt(c, byte(n))','makeNodeElt(c, byte(n+1))','treego.sort',r'^sorting '),
 'setMaxHeight pays back twice as much as it does':('treego/tree.go','totalCost -= 1 << (nBitsToDecrease - 1)','totalCost -= 1 << nBitsToDecrease','treego.height',r'^paying '),
 'setMaxHeight leaves what it has paid too much':('treego/tree.go','		for totalCost < 0 { /*','		for false && totalCost < 0 { /*','treego.height',r'^(levelled|paying) '),
 'buildCTableLog gives the root one bit':('treego/tree.go','s.nodes[nodeRoot].setNbBits(0)','s.nodes[nodeRoot].setNbBits(1)','treego.tree',r'^falling '),
 'buildCTableLog gives two symbols the same code':('treego/tree.go','valPerRank[nbits] = v + 1','valPerRank[nbits] = v','treego.tree',r'^valued '),
 'buildCTableLog begins the codes of a length too high':('treego/tree.go','			min >>= 1\n','','treego.tree',r'^starting '),
}
SLOW={
 'readNCount lets the table for offsets have a log of 9':('zstdgo/fse.go','nbBits > tablelogAbsoluteMax || t == tableOffsets && nbBits > 8','nbBits > tablelogAbsoluteMax','zstdgo.main',r'^allowed '),
 'the copy of a short input has 3 bytes, so the calls never end':('zstdgo/fse.go','var buf [4]byte','var buf [3]byte','zstdgo.main',r'^False$'),
 'readNCount reads 4 bytes where 3 are left':('zstdgo/fse.go','r-int(bitCount>>3) >= 4 {\n				b.adv','r-int(bitCount>>3) >= 3 {\n				b.adv','zstdgo.main',r'4 ≤ .*b\.data\.size - .*off\.toInt$'),
 'readNCount says that the input goes on one byte too late':('zstdgo/fse.go','	b.advance((bitCount + 7) >> 3)\n','	b.advance((bitCount + 8) >> 3)\n','zstdgo.main',r'^read '),
 'readNCount overwrites its input':('zstdgo/fse.go','	b.advance((bitCount + 7) >> 3)\n','	b.advance((bitCount + 7) >> 3)\n	b.b = make([]byte, len(b.b))\n','zstdgo.main',r'^same '),
 'readNCount goes past the end of a short input':('zstdgo/fse.go','		if pb.off > r {\n			return errors.New("corrupt input: table description longer than input")\n		}\n','','zstdgo.main',r'off\.toInt.* ≤ .*size$'),
 'readNCount refuses a table for literal lengths with a log of 9':('zstdgo/fse.go','t == tableOffsets && nbBits > 8','nbBits > 8','zstdgo.main',r'^refused '),
 'readNCount does not check the sum':('zstdgo/fse.go','	if gotTotal != 1<<s.actualTableLog {\n		return fmt.Errorf("corruption detected (total %d != %d)", gotTotal, 1<<s.actualTableLog)\n	}\n','','zstdgo.main',r'valid .*norm .*'),
 'readNCount does not check the number of symbols':('zstdgo/fse.go','	if s.symbolLen > maxSymbol+1 {\n		return fmt.Errorf("symbolLen (%d) too big", s.symbolLen)\n	}\n','','zstdgo.main',r'toNat ≤ 53$'),
}
# name: (a file of zstd, huff0 or fse, its code, what is there instead). The others change the copies that annotate.py makes; it must stop at these.
SOURCE={
 'ReadTable writes the entries of a symbol to the wrong place':('huff0/decompress.go','s.dt.single[*rank : *rank+length]','s.dt.single[*rank&^1 : *rank&^1+length]'),
 'ReadTable changes an entry after it has made it':('huff0/decompress.go','\t\tsingle := s.dt.single[*rank : *rank+length]\n','\t\tsingle := s.dt.single[*rank : *rank+length]\n\t\td.entry ^= 0x100\n'),
 'ReadTable forgets a weight before it counts them':('huff0/decompress.go','\tvar hist [4][16]uint32\n','\ts.symbolLen--\n\tvar hist [4][16]uint32\n'),
 'decode always takes a function that fills the reader once':('zstd/seqdec_amd64.go','func decodeAsm(s *sequenceDecs, br *bitReader, ctx *decodeAsmContext, lte56bits bool) int {\n','func decodeAsm(s *sequenceDecs, br *bitReader, ctx *decodeAsmContext, lte56bits bool) int {\n\tlte56bits = true\n'),
 'the assembly of encode gets one sequence too few':('zstd/seqenc_asm.go','seqIdx - stop,\n','seqIdx - stop - 1,\n'),
 'Decompress1X fills in the context before the reader is ready for the assembly':('huff0/decompress_asm.go','\t\tbr.prepareForAsm()\n\t\tctx := decompress1xContext{\n','\t\tctx := decompress1xContext{\n\t\t\tpeekBits: 0,\n\t\t}\n\t\tbr.prepareForAsm()\n\t\tctx = decompress1xContext{\n'),
 'Decompress4X takes the number of symbols before the assembly has run':('huff0/decompress_asm.go','\t\tswitch nSyms {\n\t\tcase fast4bSymbols:\n\t\t\tdecompress4x_4b','\t\tdecoded = ctx.decoded\n\t\tswitch nSyms {\n\t\tcase fast4bSymbols:\n\t\t\tdecompress4x_4b'),
 'the assembly of buildDtable gets the wrong probabilities':('zstd/fse_decoder_asm.go','&s.norm[0]','&s.norm[1]'),
 'appendHeader changes the histogram after it has given it to fse':('huff0/huff0.go','\t\tb, err := fse.Compress(huffWeight[:maxSymbolValue], s.fse)\n\t\tif err == nil && len(b) < int(symbolLen>>1) {\n','\t\thist[0] = 0\n\t\tb, err := fse.Compress(huffWeight[:maxSymbolValue], s.fse)\n\t\tif err == nil && len(b) < int(symbolLen>>1) {\n'),
 'compress1xDo changes its output through the bit writer':('huff0/compress.go','buf[:w.pos]\n	bw.close()\n','buf[:w.pos]\n	buf[0]++\n	bw.close()\n'),
 'compress4X changes its input after it has read it':('huff0/compress.go','		s.Out = s.compress1xDo(s.Out, toDo)\n','		s.Out = s.compress1xDo(s.Out, toDo)\n		toDo[0] = 0\n'),
 'buildCTableLog changes a code after it has made it':('huff0/compress.go','		valPerRank[nbits] = v + 1\n	}\n','		valPerRank[nbits] = v + 1\n	}\n	t[0].nBits = 1\n'),
 'fse.Compress changes its output through the bit writer':('fse/compress.go','\ts.Out = s.bw.out\n','\ts.Out = s.bw.out\n\ts.bw.out[0]++\n'),
 'fse.Compress changes its input while it writes the stream, and changes it back':('fse/compress.go','\terr = s.compress(in)\n','\tx := s.br.b[0]\n\ts.br.b[0] = s.br.b[1]\n\terr = s.compress(in)\n\ts.br.b[0] = x\n'),
 'executeSimple changes its output through another name':('zstd/seqdec_asm.go','\ts.out = out\n','\tif t > 0 {\n\t\ts.out[0]++\n\t}\n\ts.out = out\n'),
 'a bit reader wipes its input when it is done':('huff0/bitreader.go','func (b *bitReaderShifted) close() error {\n','func (b *bitReaderShifted) close() error {\n\tclear(b.in)\n'),
 'the buildDtable of fse changes a probability while it reads them':('fse/decompress.go','\t\tfor ss, v := range s.norm[:s.symbolLen] {\n','\t\tfor ss, v := range s.norm[:s.symbolLen] {\n\t\t\tif ss > 0 {\n\t\t\t\ts.norm[ss]--\n\t\t\t}\n\t\t\tif ss+1 < int(s.symbolLen) {\n\t\t\t\ts.norm[ss+1]++\n\t\t\t}\n'),
 'fse.Decompress skips the first byte of its input':('fse/fse.go','\ts.br.init(in)\n','\ts.br.init(in[1:])\n'),
}
def planted(f,a,b):
    """What annotate.py says with a mistake in the shipped code, in a copy of it."""
    with tempfile.TemporaryDirectory() as T:
        for d in ('zstd','huff0','fse','internal/le'):
            os.makedirs(f'{T}/{d}')
            for g in glob.glob(f'{PROOFS}/../{d}/*.go'): shutil.copy(g,f'{T}/{d}')
        for d in PACKAGES: os.makedirs(f'{T}/proofs/go/{d}')
        shutil.copy('annotate.py',f'{T}/proofs/go'); t=open(f'{T}/{f}').read()
        if t.count(a)!=1: die('no place for the mistake:',f,a)
        open(f'{T}/{f}','w').write(t.replace(a,b)); r=run(sys.executable,'-I','annotate.py',cwd=f'{T}/proofs/go'); return r.returncode,(r.stdout+r.stderr).strip()
if '--mistakes' in sys.argv or '--all-mistakes' in sys.argv:
    bad=0; open('.lake/mistake.log','w').close()
    c,o=planted('zstd/seqdec_amd64.go','package zstd\n','package zstd\n')
    if c: die('annotate.py stops without a mistake:',o)
    for n,x in SOURCE.items():
        c,o=planted(*x); ok=c==1 and o.startswith('FAIL: annotate.py:'); print('mistake in the source','caught:' if ok else 'MISSED:',n,'\n   ',o.split('\n')[0][:150]); bad+=not ok
    for n,(f,a,b,m,w) in {**MISTAKES,**(SLOW if '--all-mistakes' in sys.argv else {})}.items():
        p=f; d=os.path.dirname(f); s=open(p).read()
        if s.count(a)!=1: die('no place for the mistake:',n)
        open(p,'w').write(s.replace(a,b))
        try:
            generate(d); r=build(m); o=r.stdout+r.stderr
            goals=re.findall(r'^⊢ (.*(?:\n[ ]+.*)*)',o,re.M)  # a goal can go on, indented, on the next lines
            goals+=re.findall(r'is expected to have type\n((?:  .*\n)+)',o)  # what a step of a contract's proof needs
            goals+=re.findall(r'^a possible counterexample may satisfy the constraints\n((?:[ ]+.*\n|where\n)*)',o,re.M)  # what omega leaves
            ok=r.returncode and any(re.search(w,re.sub(r'\s+',' ',g).strip()) for g in goals) and re.search(r'error: '+re.escape(m.replace('.','/'))+r'\.lean',o) and not re.search(r'error: \S*(_gen|_proofs|lemmas)\.lean',o)
            print('mistake','caught:' if ok else 'MISSED:',n,'\n   open:','; '.join(sorted({re.sub(r'\s+',' ',g)[:110] for g in goals})[:3])); bad+=not ok
            if not ok: print(o[-1500:])
            open('.lake/mistake.log','a').write(f'== {n}\n{o}\n')
        finally: open(p,'w').write(s); generate(d)
    if bad: die(bad,'mistakes were not caught')
print('ok')
