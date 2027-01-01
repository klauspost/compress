#!/usr/bin/env python3
"""Checks that the Go code around some of the assembly keeps the promises that the proofs of the assembly assume. See README.md.

  check.py              everything but the proofs of the assembly itself: proofs/check/check.py checks those, and runs this too
  check.py STAGE        only that stage: fetch, model, proofs or report
  check.py --mistakes   then plants mistakes in the Go code around the call: Lean must reject each
  check.py --all-mistakes   also those in readNCount and one in fse: about 4 minutes each

GO2LEAN=dir uses that checkout of go2lean instead of the pinned commit. LEAN_NUM_THREADS and GOMAXPROCS limit the threads."""
import concurrent.futures,glob,os,re,shutil,subprocess,sys,tempfile
sys.dont_write_bytecode=True; sys.stdout.reconfigure(line_buffering=True)
HERE=os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE)
PROOFS=os.path.join(HERE,'..'); sys.path.insert(0,PROOFS+'/check')
import gaps
REPO='https://github.com/lizthegrey/go2lean'; COMMIT='d641acfffb47aaa58927fab71d300a9d3b78940e'
STD=['propext','Classical.choice','Quot.sound']
# What go2lean takes as given: the contracts of the functions that are //lean:trusted.
TRUSTED={'zstdgo':['fseDecoder.fillDtable'],'huffgo':['load32','load64','Decoder.decompress4X8bit']+[f'Decoder.decompress{n}x_{b}main_loop_asm' for n in '14' for b in ('4b_','8b_','')]+['Scratch.fseWeights'],'fsego':['load64'],'decgo':['load32','load64','sequenceDecs.decodeAsm','executeSimpleAsm','sequenceDecs.decodeSyncAsm'],'encgo':['encodeSeqsChunk','huff0Compress1X','huff0Compress4X','huff0Scratch.RestorePrevTable','huff0Scratch.TransferCTable','huff0ReadTable','decoded.readNCount','estLits','estSeqs','finder.parse','hashed','random','stale'],'fencgo':[],'treego':[],'streamgo':['store64'],'packgo':['Scratch.'+t for t in ('buildCTableLog','write','compressor','estTableSize','minNewSize')]}
PACKAGES=list(TRUSTED)
# The ones that stand for the assembly, which Bridge/Contracts.lean proves from the theorems about it.
ASM=[f'{p}.{t}' for p in PACKAGES for t in TRUSTED[p] if p!='packgo' and not t.startswith('huff0') and t not in ('load32','load64','store64','estLits','estSeqs','finder.parse','hashed','random','stale','decoded.readNCount','Decoder.decompress4X8bit','Scratch.fseWeights')]
def of(p,*xs): return STD+[f'{p}.{t}.trusted' for t in TRUSTED[p] if any(x in t for x in xs)]
HUFF0=('huff0Compress','huff0Scratch')
AXIOMS={**{a+'.contract':STD for a in ASM},**{'zstdgo.'+n:STD for n in ('fillDtable_possible','fillDtable_amd64','fillDtable_arm64')},**{'huffgo.'+n:STD for n in ('loop_amd64','loop_arm64','loop4_possible','loop4_amd64','loop4_arm64')},**{'decgo.'+n:STD for n in ('decode_amd64','decode_arm64','execute_amd64','execute_arm64','executes','decodeSync_amd64','decodeSync_arm64')},**{'encgo.'+n:STD for n in ('encode_amd64','encode_arm64')},'huffgo.loop_possible':STD[:2],
 'zstdgo.fseDecoder.readAndBuild.correct':of('zstdgo','fillDtable'),'huffgo.Decoder.Decompress1X.correct':of('huffgo','load','decompress1'),'huffgo.Decoder.Decompress4X.correct':of('huffgo','load','decompress4'),
 'decgo.sequenceDecs.decode.correct':of('decgo','decodeAsm'),'decgo.sequenceDecs.executeSimple.correct':of('decgo','execute'),
 'decgo.sequenceDecs.decodeSyncSimple.correct':of('decgo','decodeSync'),'encgo.encodeSeqs.correct':of('encgo','encode'),'encgo.fseEncoder.buildCTable.correct':STD,'encgo.fseEncoder.normalizeCountMax.correct':STD,'encgo.blockEnc.genCodes.correct':STD,'encgo.blockEnc.chooseComp.correct':STD,'encgo.fseEncoder.setBits.correct':STD,'encgo.fseEncoder.writeCount.correct':STD,'encgo.encodeStream.correct':of('encgo','encode'),'encgo.blockEnc.encodeTables.correct':STD,'encgo.blockEnc.encodeLiterals.correct':of('encgo',*HUFF0),'encgo.blockEnc.encodeLits.correct':of('encgo',*HUFF0),'encgo.blockEnc.encodeRawTo.correct':STD,'encgo.blockEnc.encodeRLE.correct':STD,'encgo.blockEnc.encodeBlock.correct':of('encgo','encode',*HUFF0),'encgo.blockEnc.encode.correct':of('encgo','encode',*HUFF0,'est'),'encgo.encodeAll.correct':STD+[a for a in of('encgo','') if a not in of('encgo','read','Read')],'encgo.loadDict.correct':of('encgo','read','Read'),'encgo.encodeNew.correct':STD+[a for a in of('encgo','') if a not in of('encgo','read','Read')],'Zstd.Enc.fits_of':STD[:2],
 'zstdgo.meanings.correct':STD,'zstdgo.fseDecoder.rle.correct':STD,'zstdgo.predefined.correct':of('zstdgo','fillDtable'),'huffgo.ReadTable.correct':of('huffgo','fseWeights'),'huffgo.Scratch.fseWeights.contract':of('fsego','load64'),'huffgo.Scratch.fseWeights.possible':STD,'fsego.Decompress.correct':of('fsego','load64'),'decgo.sequenceDecs.initialize.correct':of('decgo','load32'),'decgo.bitReader.init.correct':of('decgo','load'),
 'fencgo.Compress.correct':STD,"fencgo.huffTable.appendHeader'.correct":STD,'Zstd.Written.readBack':STD,'treego.Scratch.buildCTableLog.correct':STD,'streamgo.Scratch.compress1xDo.correct':of('streamgo','store'),'streamgo.Scratch.compress4X.correct':of('streamgo','store'),
 'packgo.Compress1X.correct':of('packgo',''),'packgo.Compress4X.correct':of('packgo',''),'packgo.Scratch.RestorePrevTable.correct':STD,'packgo.Scratch.TransferCTable.correct':STD,'packgo.calls_possible':STD,
 **{f'encgo.huff0Compress{n}X.contract':of('packgo','') for n in '14'},'encgo.huff0Scratch.RestorePrevTable.contract':STD,'encgo.huff0Scratch.TransferCTable.contract':STD,'encgo.huff0_possible':STD,'encgo.huff0ReadTable.contract':of('huffgo','fseWeights'),'encgo.decoded.readNCount.contract':of('zstdgo','fillDtable'),'encgo.dict_possible':STD,
 'packgo.Scratch.buildCTableLog.contract':STD,'packgo.Scratch.write.contract':STD,'packgo.Scratch.compressor.contract':of('streamgo','store'),'Zstd.Written.packedBack':STD,'Zstd.Written.oneFront':STD,'Zstd.Written.limits':STD,'Zstd.Written.oneBlock':STD,'Zstd.Written.assumed':STD,'Zstd.Written.oneFrame':STD,'Zstd.Written.oneFile':STD,'Zstd.Written.returned':STD,'Zstd.Upstream.decoded':STD,'Zstd.Upstream.agrees':STD,'Zstd.Upstream.fronted':STD,'Zstd.Upstream.decompresses':STD,'Zstd.Upstream.describes':STD,'Zstd.Upstream.unpacks':STD,'Zstd.Written.chain':['propext','Classical.choice']}
MODULES=sorted({f[:-len('.lean')].replace(os.sep,'.') for p in ('Bridge','TCB','TCB/Call',*PACKAGES) for f in glob.glob(p+'/*.lean')}|{f'{p}.{p}_gen' for p in PACKAGES}|{'All'})
# What upstream zstd says of the format. Only the claims in `Zstd.Upstream` are about it.
SPEC=['Zstd.'+m for m in ('Basic','Bits','Block','Decode','Dictionary','Execution','Frame','Fse','History','Huffman','Literals','Sequences','Xxhash64')]
# What the theorems state that are not about one function.
STATES={'decgo.executes':'decgo.Executes','Zstd.Enc.fits_of':'Zstd.Enc.FitsOf','Zstd.Written.packedBack':'Zstd.Written.PackedBack','Zstd.Written.oneFront':'Zstd.Written.OneFront','Zstd.Written.limits':'Zstd.Written.Limits','Zstd.Written.oneBlock':'Zstd.Written.OneBlock','Zstd.Written.assumed':'Zstd.Written.Assumed','Zstd.Written.oneFrame':'Zstd.Written.OneFrame','Zstd.Written.oneFile':'Zstd.Written.OneFile','Zstd.Written.returned':'Zstd.Written.Returned','Zstd.Upstream.decoded':'Zstd.Upstream.Decoded','Zstd.Upstream.agrees':'Zstd.Upstream.Agrees','Zstd.Upstream.fronted':'Zstd.Upstream.Fronted','Zstd.Upstream.decompresses':'Zstd.Upstream.Decompresses','Zstd.Upstream.describes':'Zstd.Upstream.Describes','Zstd.Upstream.unpacks':'Zstd.Upstream.Unpacks','Zstd.Written.chain':'Zstd.Written.Chain',
 'packgo.calls_possible':'packgo.CallsPossible','encgo.huff0_possible':'encgo.Huff0Possible','encgo.dict_possible':'encgo.DictPossible','huffgo.Scratch.fseWeights.possible':'huffgo.Scratch.fseWeights.Possible','Zstd.Written.readBack':'Zstd.Written.ReadBack'}
# What the README claims. The proofs of the packages that are not here only serve these.
CLAIMED=[n for n in AXIOMS if n.endswith('.correct') and n.split('.')[0] not in ('fsego','fencgo','treego','streamgo')]+[*STATES]+[f'Zstd.{a}.{x}' for a in ('AMD64','ARM64') for x in ('sum64_vg','writeBlocks_vg')]
# What is trusted for that in the place of a proof: that a call is a run of a function that is proved, and the contracts of the others.
CALLS=[a[:-len('contract')]+('IsAsm' if a[:-len('.contract')] in ASM else 'IsCall') for a in AXIOMS if a.endswith('.contract')]
GIVEN=[f'{p}.{t}.trusted' for p in PACKAGES for t in TRUSTED[p] if f'{p}.{t}.contract' not in AXIOMS]
# check/match.py compares the listings with the machine code.
LISTINGS=[f'Zstd.{a}.{x}' for a in ('AMD64','ARM64') for x in ('fse','huff1','huff4','enc','dec','exe','syn','sum','blk')]+[f'Zstd.{x}.Lab' for x in ('Fse','Huff1','Huff4','Enc','Dec','Exe','Sync','Sum','Blocks')]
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
def trusted(*more,mods=[]):
    roots=[n[:-len('correct')]+'spec' if n.endswith('.correct') else n for n in CLAIMED]+CALLS+GIVEN
    return gaps.trusted(MODULES+['Zstd.AMD64.Xxh','Zstd.ARM64.Xxh']+mods,roots+[*more],LISTINGS,['Init','Std','Lean','Go2Lean','VerifiedGarbage'],SPEC,[f'{p}.{p}_gen' for p in PACKAGES])
def build(*m): return run('lake','build',*(m or ['Verify']))

def model():
    must('annotate.py',sys.executable,'-I','annotate.py'); generate(*PACKAGES)
    print('model: up to date with the Go code')
def audit(*more):
    kind=lambda n:'contract' if n.endswith('.contract') else 'spec' if n.endswith('.correct') else 'is' if n in STATES else ''
    return gaps.audit(MODULES+[*more],STD+[f'{p}.{t}.trusted' for p in PACKAGES for t in TRUSTED[p]],{n:(kind(n),a,[STATES[n]] if n in STATES else [],0) for n,a in AXIOMS.items()},[f'{p}.{p}_gen' for p in PACKAGES]+[*more])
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
    n,out=audit()
    if not n: die('axioms and contracts:',out[:4000])
    k,out=trusted()
    if not k: die('something outside TCB and contracts.go says what is claimed, or could change what that means. If Lean calls it by a new name, read what it does, and then add it to `known` or `classes` in check/gaps.py:',out[:4000])
    print(f'trusted: all {k} definitions that the claims are made of are in TCB, Zstd/TCB, the files contracts.go or what go2lean makes of the Go code')
    with concurrent.futures.ThreadPoolExecutor(min(4,os.cpu_count() or 1)) as ex:
        for m,r in zip(MODULES+SPEC,ex.map(lambda m:run('lake','env','leanchecker',m),MODULES+SPEC)):
            if r.returncode: ex.shutdown(cancel_futures=True); die('leanchecker '+m,(r.stdout+r.stderr)[-4000:])
    print(f'proofs: Lean accepts all {len(AXIOMS)} theorems about the Go code and the {n} declarations that they are made of, and leanchecker all {len(MODULES+SPEC)} modules')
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
 'Decompress1X wipes its input when nothing reads it any more':('huffgo/decompress.go','	err = br.close()\n	return dst, err\n','	err = br.close()\n	src[0] = 0\n	return dst, err\n','huffgo.dec',r'^eq '),
 'Decompress1X changes the table of its Decoder':('huffgo/decompress.go','	err = br.close()\n	return dst, err\n','	err = br.close()\n	d.actualTableLog = 0\n	return dst, err\n','huffgo.dec',r'^equal '),
 'Decompress4X does not prepare the readers for the assembly':('huffgo/decompress.go','			br[i].prepareForAsm()\n','			_ = i\n','huffgo.dec4',r'^prepared4 '),
 'Decompress4X does not look whether the last stream is long enough for the assembly':('huffgo/decompress.go',' && br[3].canUseAsm()','','huffgo.dec4',r'^prepared4 '),
 'Decompress4X lets the assembly write past the end of a stream\'s output':('huffgo/decompress.go','limit := dstEvery - nSyms - 2','limit := dstEvery','huffgo.dec4',r'^asked4 '),
 'Decompress4X takes the loop for 4 bits when codes have 5':('huffgo/decompress.go','	if d.actualTableLog <= 4 {\n		nSyms','	if d.actualTableLog <= 5 {\n		nSyms','huffgo.dec4',r'actualTableLog\.toNat ≤ 4$'),
 'Decompress4X goes on in the wrong place after the assembly':('huffgo/decompress.go','base = decoded / 4','base = decoded / 2','huffgo.dec4',r'^mid4 '),
 'Decompress4X writes one byte more than there is room for':('huffgo/decompress.go','offset >= endsAt','offset > endsAt','huffgo.dec4',r'\.data\.size$'),
 'Decompress4X takes a last stream of no bytes':('huffgo/decompress.go','start+length >= len(src)','start+length > len(src)','huffgo.dec4',r'^split4 '),
 'Decompress4X wipes its input when nothing reads it any more':('huffgo/decompress.go','	return slices.Clone(dst), nil\n','	src[0] = 0\n	return slices.Clone(dst), nil\n','huffgo.dec4',r'^eq '),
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
 'normalizeCountMax does not give out what is left':('encgo/counts.go','	s.norm[largest] += stillToDistribute\n','','encgo.norm',r'^Done '),
 'normalizeCountMax takes a block with two codes for one with one':('encgo/counts.go','	if s.maxCount == length {\n','	if s.maxCount >= length-1 {\n','encgo.norm',r'^True ↔ .*maxCount'),
 'zstd takes a table log that is one less than what the symbols need':('encgo/counts.go','		tableLog = minBits\n','		tableLog = minBits - 1\n','encgo.norm',r'^tally '),
 'normalizeCount2 does not count the cells of rare symbols':('encgo/counts.go','			s.norm[i] = -1\n			distributed++\n','			s.norm[i] = -1\n','encgo.share',r'^RareAt '),
 'normalizeCount2 gives cells to rare symbols too, which then have none':('encgo/counts.go','if s.norm[i] > 0 {','if s.norm[i] != 0 {','encgo.share',r'^RoundAt '),
 'normalizeCount2 gives each symbol its share from the start':('encgo/counts.go','			tmpTotal = end\n','','encgo.share',r'^RestAt '),
 'zstd writes 24 zeros in steps of 3, for which the bits have no room':('encgo/counts.go','for charnum >= start+24 {','for charnum > start+24 {','encgo.count',r'^Waits '),
 'zstd reserves one byte too few for the description':('encgo/counts.go',' >> 3) + 3 + 2\n',' >> 3) + 3 + 1\n','encgo.count',r'^At '),
 'zstd writes one byte too many behind the description':('encgo/counts.go','(bitCount + 7) / 8','(bitCount + 8) / 8','encgo.count',r'^headed '),
 'writeCount changes the encoder':('encgo/counts.go','	return out[:outP], nil\n','	s.reUsed = true\n	return out[:outP], nil\n','encgo.count',r'^equal '),
 'zstd does not write how many zeros follow a zero':('encgo/counts.go','		previous0 = count == 1\n','		previous0 = false\n','encgo.count',r'^At '),
 'approxSize does not see that a table lacks a code':('encgo/choose.go','		if s.norm[i] == 0 {\n			return math.MaxUint32\n		}\n','','encgo.pick',r'covers0 '),
 'approxSize takes a table with one code fewer':('encgo/choose.go','if int(s.symbolLen) < len(hist) {','if int(s.symbolLen) < len(hist)-1 {','encgo.pick',r'covers '),
 'approxSize takes a table for a block with one code':('encgo/choose.go','	if s.useRLE {\n		// We will never','	if s.useRLE && len(hist) == 0 {\n		// We will never','encgo.pick',r'covers '),
 'setRLE leaves a table of more than one state':('encgo/choose.go','	s.ct.stateTable = s.ct.stateTable[:1]\n','','encgo.pick',r'^single '),
 'chooseComp adds the table log to the estimate for a table that lacks a code':('encgo/choose.go','	if predefSize != math.MaxUint32 {\n		predefSize += uint32(preDef.actualTableLog)\n	}\n','	predefSize += uint32(preDef.actualTableLog)\n','encgo.choose',r'^knows '),
 'chooseComp takes the predefined table where the previous one is meant':('encgo/choose.go','		return prev, compModeRepeat, prevSize, nil\n	}\n	if !b.highRatio','		return preDef, compModeRepeat, prevSize, nil\n	}\n	if !b.highRatio','encgo.choose',r'^equal '),
 'chooseComp uses a table log of 9 for offsets':('encgo/choose.go','normalizeCountMax(nSeq, maxLog)','normalizeCountMax(nSeq, 9)','encgo.choose',r'actualTableLog.* ≤ '),
 'chooseComp takes the table for one code when one sequence has another':('encgo/choose.go','	if cur.maxCount == nSeq {\n','	if cur.maxCount >= nSeq-1 {\n','encgo.choose',r'^only '),
 'chooseComp clears the margin of the block':('encgo/choose.go','	default:\n		return cur, compModeFSE, nSizePrev, nil\n','	default:\n		b.seqMargin = 0\n		return cur, compModeFSE, nSizePrev, nil\n','encgo.choose',r'seqMargin'),
 'zstd has the wrong code for a literal length of 18':('encgo/codes.go','	16, 16, 17, 17, 18, 18, 19, 19,\n','	16, 16, 16, 17, 18, 18, 19, 19,\n','encgo.codes',r'Part\.ll llCodeTable'),
 'mlCode gives large match lengths the code before theirs':('encgo/codes.go','const mlDeltaCode = 36','const mlDeltaCode = 35','encgo.codes',r'^namesML '),
 'genCodes stores the code of an offset for a match length':('encgo/codes.go','seq.mlCode = v','seq.ofCode = v','encgo.codes',r'^coded '),
 'genCodes counts a code for offsets among the literal lengths':('encgo/codes.go','		ofEnc.count[v]++\n','		llEnc.count[v]++\n','encgo.codes',r'^talliedOF '),
 'genCodes leaves the last count of the block before':('encgo/codes.go','for i := range maxMatchLengthSymbol + 1 {','for i := range maxMatchLengthSymbol {','encgo.codes',r'^talliedML '),
 'histMax gives the first of the largest counts as the last symbol':('encgo/codes.go','		if v != 0 {\n			ms = i\n','		if v > mc {\n			ms = i\n','encgo.codes',r'^seen '),
 'HistogramFinished forgets the last symbol':('encgo/codes.go','s.symbolLen = uint16(maxSymbol) + 1','s.symbolLen = uint16(maxSymbol)','encgo.codes',r'^finished '),
 'genCodes clears the margin of the block':('encgo/codes.go','	// No bounds checks after here:\n','	b.seqMargin = 0\n	// No bounds checks after here:\n','encgo.codes',r'seqMargin'),
 "zstd's flush32 leaves a bit of what it has written":('encgo/bits.go','	b.bitContainer >>= 32\n','	b.bitContainer >>= 31\n','encgo.bits',r'^moved '),
 "zstd's close writes no end mark":('encgo/bits.go','	b.addBits16Clean(1, 1)\n','','encgo.bits',r'^fencgo\.added '),
 'cState.init rounds the number of bits down':('encgo/bits.go','(first.deltaNbBits + (1 << 15)) >> 16','first.deltaNbBits >> 16','encgo.bits',r'^landed '),
 'cState.init leaves the state of a table for one code':('encgo/bits.go','		ct.stateTable[0] = uint16(0)\n','','encgo.bits',r'^landed '),
 'cState.init clears the first transform':('encgo/bits.go','	c.state = ct.stateTable[lu]\n','	c.state = ct.stateTable[lu]\n	if len(ct.symbolTT) > 0 {\n		ct.symbolTT[0] = symbolTransform{}\n	}\n','encgo.bits',r'^besides '),
 'setBits changes the predefined tables':('encgo/bits.go','	if s.reUsed || s.preDefined {\n','	if s.reUsed {\n','encgo.bits',r'^equal '),
 'setBits gives each literal length its number for its extra bits':('encgo/bits.go','		s.ct.symbolTT[i].outBits = v\n','		s.ct.symbolTT[i].outBits = uint8(i)\n','encgo.bits',r'^extra '),
 'the type of a block is added to the one before':('encgo/header.go','	const mask = 1 | (((1 << 24) - 1) ^ 7)\n','	const mask = 1 | (((1 << 24) - 1) ^ 1)\n','encgo.header',r'^typeSet '),
 'a block that is not the last loses its type':('encgo/header.go','		const mask = (1 << 24) - 2\n','		const mask = (1 << 24) - 8\n','encgo.header',r'^lastSet '),
 'the size of 32 literals goes in five bits':('encgo/header.go','	case inBits < 5:\n','	case inBits <= 6:\n','encgo.header',r'^rawSized '),
 'four streams are written as one':('encgo/header.go','		if !single {\n','		if single {\n','encgo.header',r'^packSized '),
 'the size of the compressed literals begins one bit too low':('encgo/header.go','(uint64(compLen) << (10 + 4))','(uint64(compLen) << (9 + 4))','encgo.header',r'^packSized '),
 'the literals header of 4 bytes is written with 3':('encgo/header.go','		b = append(b, uint8(h), uint8(h>>8), uint8(h>>16), uint8(h>>24))\n','		b = append(b, uint8(h), uint8(h>>8), uint8(h>>16))\n','encgo.header',r'^False$'),
 'the contract of buildDtable_asm asks for any description':('zstdgo/helpers.go','full(*ext) && asmOk(*s, *ext)\n//lean:ensures s != nil && result == nil','full(*ext) && full(*ext)\n//lean:ensures s != nil && result == nil','Bridge.Contracts',r'asmOk|\.Ok'),
 'the contract of the loop for 4 bits allows codes of 5':('huffgo/helpers.go','d.actualTableLog <= 4 && full(','d.actualTableLog <= 5 && full(','Bridge.Contracts',r'≤ .*Z\.n14\.log|≤ .*4'),
 'the contract of the loop for four streams allows codes of 12 bits':('huffgo/helpers.go','d.actualTableLog <= 11 && asked4(','d.actualTableLog <= 12 && asked4(','Bridge.Contracts',r'≤ .*Z\.n5\.log|≤ .*11'),
 'the contract of decode does not ask for few bits':('decgo/helpers.go','len(s.br.in) < 1<<45 && (lte56bits ==> few(*s))','len(s.br.in) < 1<<45 && (lte56bits ==> good(*s))','Bridge.Contracts',r'^few '),
 'the contract of executeSimple asks for 31 bytes behind the literals':('decgo/helpers.go','!useSafe ==> len(literals)+32 <=','!useSafe ==> len(literals)+31 <=','Bridge.Contracts',r'\+ 32 ≤'),
 'the contract of decodeSync asks for 31 bytes behind the literals':('decgo/helpers.go','(!useSafe ==> len(s.literals)+32 <=','(!useSafe ==> len(s.literals)+31 <=','Bridge.Contracts',r'\+ 32 ≤'),
 'the contract of encodeSeqs asks for one byte too few':('encgo/helpers.go','12*(seqIdx-stop)+16 <= len(buf)','12*(seqIdx-stop)+15 <= len(buf)','Bridge.Contracts',r'\+ 16 ≤'),
 'ReadTable gives an encoder codes that are one bit too short':('huffgo/table.go','nBits: uint8(d.entry)','nBits: uint8(d.entry - 1)','huffgo.readtable',r'^keyed '),
 'ReadTable gives an encoder the code of another symbol':('huffgo/table.go','>> (w - 1)),','>> w),','huffgo.readtable',r'^keyed '),
 'ReadTable lets an encoder go back to an older table':('huffgo/table.go','	s.canRestore = false\n','','huffgo.readtable',r'\.canRestore = true$'),
 'ReadTable changes the table log for an encoder behind its loop':('huffgo/table.go','	return in, nil\n','	s.prevTableLog = 3\n	return in, nil\n','huffgo.readtable',r'^coded '),
 'ReadTable takes compressed weights with a table log of 7':('huffgo/table.go','if in[0]&15+5 > 6 {','if in[0]&15+5 > 7 {','huffgo.readtable',r'^low6 |% 16 ≤ 1$'),
 'fse does not see that a state can need no bits':('fsego/fse.go','					s.zeroBits = true\n','					s.zeroBits = false\n','fsego.table',r'^small'),
 'fse gives the states of a symbol in the wrong order':('fsego/fse.go','symbolNext[symbol] = nextState + 1','symbolNext[symbol] = nextState','fsego.table',r'^built '),
 'fse starts the stream one bit too high':('fsego/reader.go','8 - uint8(highBits','7 - uint8(highBits','fsego.reader',r'^starts '),
 'fse fills 4 bytes where 3 are left':('fsego/reader.go','	if b.off > 4 {','	if b.off > 3 {','fsego.reader',r'.'),
 'fse forgets the last weight, which the other state has':('fsego/fse.go','			s.Out = append(s.Out, s2.final(s.decTable))\n			br.in = nil\n','			br.in = nil\n','fsego.decompress',r'^decoded '),
 'fse does not look whether the stream has the two first states':('fsego/fse.go','8*br.off < 2*uint(s.actualTableLog) {','8*br.off < uint(s.actualTableLog) {','fsego.decompress',r'^turning '),
 'the stream of a block ends with the states in another order':('encgo/stream.go','	ml.flush(wr, mlEnc.actualTableLog)\n	of.flush(wr, ofEnc.actualTableLog)\n','	of.flush(wr, ofEnc.actualTableLog)\n	ml.flush(wr, mlEnc.actualTableLog)\n','encgo.stream',r'^said '),
 'the last sequence of a block has its match length before its literal length':('encgo/stream.go','	wr.addBits32NC(s.litLen, llB.outBits)\n	wr.addBits32NC(s.matchLen, mlB.outBits)\n','	wr.addBits32NC(s.matchLen, mlB.outBits)\n	wr.addBits32NC(s.litLen, llB.outBits)\n','encgo.stream',r'^said '),
 'the states for offsets begin at the code of a match length':('encgo/stream.go','of.init(&ofEnc.ct, ofB)','of.init(&ofEnc.ct, mlB)','encgo.stream',r'^lands '),
 'the last offset of a block has no room in the bit writer':('encgo/stream.go','	wr.addBits32NC(s.matchLen, mlB.outBits)\n	wr.flush32()\n','	wr.addBits32NC(s.matchLen, mlB.outBits)\n','encgo.stream',r'nBits'),
 'offsets get the extra bits of match lengths':('encgo/stream.go','ofEnc.setBits(nil)','ofEnc.setBits(slices.Clone(mlBitsTable[:]))','encgo.stream',r'^extended 1 '),
 'encodeStream wipes what is written before it begins':('encgo/stream.go','	wr := new(bitWriter)\n','	clear(output)\n	wr := new(bitWriter)\n','encgo.stream',r'^said '),
 'a block has the modes of offsets and match lengths in the wrong order':('encgo/tables.go','uint8(ofMode)<<4 | uint8(mlMode)<<2','uint8(mlMode)<<4 | uint8(ofMode)<<2','encgo.tables',r'^fronted '),
 'a block has the low byte of the number of sequences first':('encgo/tables.go','128+uint8(n>>8), uint8(n))','128+uint8(n), uint8(n>>8))','encgo.tables',r'^fronted '),
 'a block says 128 sequences in one byte':('encgo/tables.go','case len(sequences) < 128:','case len(sequences) <= 128:','encgo.tables',r'^fronted '),
 'a block has the table for match lengths before that for offsets':('encgo/tables.go','	out, err = ofEnc.writeCount(out)\n	if err != nil {\n		return out, nil, nil, nil, 0, 0, 0, err\n	}\n	out, err = mlEnc.writeCount(out)\n','	out, err = mlEnc.writeCount(out)\n	if err != nil {\n		return out, nil, nil, nil, 0, 0, 0, err\n	}\n	out, err = ofEnc.writeCount(out)\n','encgo.tables',r'^fronted '),
 'the table for offsets can have a log of 9':('encgo/tables.go','sequences[0].ofCode, 8)','sequences[0].ofCode, 9)','encgo.tables',r'^suits 1 '),
 'offsets are written with the table of match lengths':('encgo/tables.go','	ofEnc, ofMode, _, err := b.chooseComp(len(sequences), nil, ofCur, ofPrev, ofStd,','	ofEnc, ofMode, _, err := b.chooseComp(len(sequences), nil, ofCur, mlPrev, ofStd,','encgo.tables',r'^suits 1 '),
 'encodeTables wipes what is written before it begins':('encgo/tables.go','	out := slices.Clone(output)\n','	clear(output)\n	out := slices.Clone(output)\n','encgo.tables',r'^fronted '),
 'literals with a new table are said to need the old one':('encgo/lits.go','		if reUsed {\n			lh.setType(','		if !reUsed {\n			lh.setType(','encgo.lits',r'^littered '),
 'literals that are all the same are said to be raw':('encgo/lits.go','lh.setType(literalsBlockRLE)','lh.setType(literalsBlockRaw)','encgo.lits',r'^littered '),
 'one stream of literals has the header of four':('encgo/lits.go','		single = true\n','		single = false\n','encgo.lits',r'^littered '),
 'a table of literals that is not written stays for the next block':('encgo/lits.go','			b.dropUnwrittenTable(litEnc, reUsed)\n','','encgo.lits',r'^(littered|undone) '),
 'dropUnwrittenTable drops the table that the decoder has':('encgo/lits.go','	case reUsed:\n','	case !reUsed:\n','encgo.lits',r'^dropped '),
 'the literals section wipes what is written before it':('encgo/lits.go','	result = slices.Clone(output)\n','	clear(output)\n	result = slices.Clone(output)\n','encgo.lits',r'^littered '),
 'compressed literals can be longer than raw ones':('encgo/lits.go','len(out)+5 > len(literals)','len(out) > len(literals)','encgo.lits',r'.'),
 'zstd takes literals for all the same when huff0 says that they do not get shorter':('encgo/helpers.go','err == huff0ErrIncompressible ==> hard(true,','err == huff0ErrIncompressible ==> uniform(true,','encgo.huff0',r'.'),
 'encodeLits says that the next block can use its own table while that of the dictionary waits':('encgo/blocks.go','\tif tiny || raw {\n\t\tbh.setType(blockTypeRaw)\n','\tif tiny || raw {\n\t\tlitEnc.Reuse = huff0ReusePolicyAllow\n\t\tbh.setType(blockTypeRaw)\n','encgo.blocks',r'^waits '),
 'a block of literals leaves out the number of sequences':('encgo/blocks.go','	result = append(result, 0)\n','','encgo.blocks',r'^alone '),
 'a block of literals says that it is one byte shorter':('encgo/blocks.go','uint32(len(out) + lh.size() + 1)','uint32(len(out) + lh.size())','encgo.blocks',r'^alone '),
 'encodeLits does not say that a block has used the table of the dictionary':('encgo/blocks.go','		used = true\n','','encgo.blocks',r'^alone '),
 'literals that are all the same make a block of the raw type':('encgo/blocks.go','		bh.setType(blockTypeRLE)\n','		bh.setType(blockTypeRaw)\n','encgo.blocks',r'^alone '),
 'a block of literals can be longer than a raw one':('encgo/blocks.go','len(out)+lh.size() >= len(lits)','len(out)+lh.size() > len(lits)','encgo.blocks',r'.'),
 'encodeRLE says that there is one byte less':('encgo/blocks.go','	bh.setSize(length)\n','	bh.setSize(length - 1)\n','encgo.blocks',r'^sizeSet '),
 'encodeRawTo says that its bytes are one that is repeated':('encgo/blocks.go','	bh.setType(blockTypeRaw)\n	dst =','	bh.setType(blockTypeRLE)\n	dst =','encgo.blocks',r'^typeSet '),
 'encodeBlock keeps the table that huff0 made for literals that it drops':('encgo/block.go','\t\tif newTable {\n\t\t\tlitEnc.RestorePrevTable()\n\t\t}\n','','encgo.block',r'^blocked '),
 'encodeBlock does not go back to the old offsets for a raw block':('encgo/block.go','\t\tresult = b.encodeRawTo(result, org)\n\t\tpopped = true\n','\t\tresult = b.encodeRawTo(result, org)\n','encgo.block',r'^blocked '),
 'encodeBlock counts the header in the size of the block':('encgo/block.go','\tbh.setSize(uint32(len(result)-bhOffset) - 3)\n','\tbh.setSize(uint32(len(result) - bhOffset))\n','encgo.block',r'^blocked '),
 'encodeBlock keeps the table of a dictionary that a block has used':('encgo/block.go','\tused = dictLitEnc != nil\n','','encgo.block',r'^blocked '),
 'encodeBlock takes an offset of 2 for a repeated byte':('encgo/block.go','seq.offset-3 == 1','seq.offset-3 == 2','encgo.block',r'^(blocked|.*< 2097152|.*org\.data\.size \+ 3)'),
 'encodeBlock can write a block that is longer than a raw one':('encgo/block.go','len(result)-3-bhOffset >= size','len(result)-3-bhOffset >= size+9','encgo.block',r'.'),
 'setPrev keeps the table for match lengths as that for offsets':('encgo/block.go','\tcompareSwap(ofMode, ofCur, ofPrev)\n','\tcompareSwap(mlMode, ofCur, ofPrev)\n','encgo.block',r'^(blocked|blank|previous) '),
 'setPrev keeps an old table that the block has not used':('encgo/block.go','\tprev.symbolLen = 0\n','','encgo.block',r'^swapped |^.*(apart|= |∧)'),
 'encode takes a part of one repeated byte for one that has changed the repeated offsets':('encgo/split.go','if blockType(result[hdr]>>1&3) == blockTypeCompressed {','if blockType(result[hdr]>>1&3) != blockTypeRaw {','encgo.whole',r'^(ongoing|completed) '),
 'encode goes back to the old offsets after a part that has changed them':('encgo/split.go','		if popped {\n			recentOffsets','		if !popped {\n			recentOffsets','encgo.whole',r'^(ongoing|completed) '),
 'encode marks each part as the last block':('encgo/split.go','b.last = last && i == len(sp.parts)-1','b.last = last','encgo.whole',r'^(ongoing|completed) '),
 'encode uses the table of a dictionary for each part':('encgo/split.go','unused(dictLitEnc, used)','unused(dictLitEnc, false)','encgo.whole',r'^(ongoing|completed|waits) '),
 'encode keeps parts that are longer than one block':('encgo/split.go','if len(result)-start <= len(org)+3 {','if len(result)-start <= len(org)+4 {','encgo.whole',r'data\.size \+ 3$'),
 'restore leaves an offset that resolveReps has changed':('encgo/split.go','		sequences[o[0]].offset = o[1]\n','		sequences[o[0]].offset = o[0]\n','encgo.whole',r'^putBack '),
 'restore lets huff0 use a table that no decoder has':('encgo/split.go','	litEnc.Reuse = kept.reuse\n','','encgo.whole',r'^saved '),
 'resolveReps writes an offset that is one too low':('encgo/split.go','s.offset = c + 3','s.offset = c + 2','encgo.parts',r'^(settled|noted) '),
 'repOffset forgets that a code means one less without literals':('encgo/split.go','		return r[0] - 1\n','		return r[0]\n','encgo.parts',r'^(meant|repOffset) '),
 'splitParts drops the literals behind the last sequence':('encgo/split.go','lits: p.lits - lits, seqs','lits: 0, seqs','encgo.cuts',r'^parted '),
 'the header says that a checksum follows when none does':('encgo/file.go','	if f.Checksum {\n','	if !f.Checksum {\n','encgo.frame',r'4 \* f\.Checksum\.toNat'),
 'the header gives a size that is one too high':('encgo/file.go','f.ContentSize -= 256','f.ContentSize -= 255','encgo.frame',r'conv \(f\.ContentSize - 256\)'),
 'the padding says that it is longer than it is':('encgo/file.go','	result = append(result, uint8(f), uint8(f>>8), uint8(f>>16)','	result = append(result, uint8(f+1), uint8(f>>8), uint8(f>>16)','encgo.tail',r'^skipped '),
 'the padding can be shorter than its own header':('encgo/file.go','	for toAdd < skippableFrameHeader {','	for toAdd < skippableFrameHeader-1 {','encgo.tail',r'.'),
 'the checksum is written the wrong way round':('encgo/file.go','crc[7], crc[6], crc[5], crc[4]','crc[4], crc[5], crc[6], crc[7]','encgo.tail',r'data\[4\]!\.toNat = .*data\[7\]!\.toNat'),
 'a file begins without the tables of its dictionary':('encgo/file.go','	seed(2, mlPrev, d.mlEnc)\n','','encgo.loads',r'^begun '),
 'a file begins with the Huffman table of the file before':('encgo/file.go','	litEnc.Reuse = huff0ReusePolicyNone\n','','encgo.loads',r'^(begun|waits) '),
 'encodeAll uses the Huffman table of the dictionary for each block':('encgo/file.go','		b.last = false\n		dictLitEnc = nil\n','		b.last = false\n','encgo.files',r'^(waits|between) '),
 'encodeAll marks no block as the last one':('encgo/file.go','		if len(rest) == 0 {\n			b.last = true\n		}\n','','encgo.files',r'^between '),
 'encodeAll leaves the number of the dictionary out of the header':('encgo/file.go','		id = d.id\n','		id = d.id >> 1\n','encgo.file',r'^written '),
 'encodeAll writes a checksum that the header does not announce':('encgo/file.go','Checksum:      o.crc,','Checksum:      false,','encgo.file',r'^written '),
 'newDictSeqEncoder takes the extra bits of match lengths for literal lengths':('encgo/load.go','		e.setBits(slices.Clone(llBitsTable[:]))\n','		e.setBits(slices.Clone(mlBitsTable[:]))\n','encgo.fresh',r'^suited 0 '),
 'newDictSeqEncoder forgets the table log':('encgo/load.go','	e.actualTableLog = src.actualTableLog\n','','encgo.fresh',r'^carried '),
 'the byte reader turns two bytes round':('encgo/load.go','v0 | (v1 << 8) | (v2 << 16)','v0 | (v2 << 8) | (v1 << 16)','encgo.reads',r'^word '),
 'loadDict takes the table of match lengths for the one of offsets':('encgo/load.go','d.ofEnc = newDictSeqEncoder(ofDec,','d.ofEnc = newDictSeqEncoder(mlDec,','encgo.dicts',r'^dictionary '),
 'loadDict reads the second repeated offset into the place of the first':('encgo/load.go','d.offsets[1] = int(br.Uint32())','d.offsets[0] = int(br.Uint32())','encgo.dicts',r'if k = \(Int64\.toInt 1\)\.toNat'),
 'loadDict takes a repeated offset from before the content':('encgo/load.go','d.offsets[0] > len(d.content) || ','','encgo.dicts',r'\(Int64\.toInt 0\)\.toNat\]!\.toInt$'),
 'loadDict takes a dictionary with the number 0':('encgo/load.go','	if d.id == 0 {','	if d.id == 1 {','encgo.dicts',r'^¬a\S* = 0$'),
 'a predefined table of the encoder has two probabilities the wrong way round':('encgo/new.go','			1, 4, 3, 2,','			1, 3, 4, 2,','encgo.new',r'^usual 2 '),
 'initPredefined takes the extra bits of match lengths for literal lengths':('encgo/new.go','		enc.setBits(slices.Clone(llBitsTable[:]))\n','		enc.setBits(slices.Clone(mlBitsTable[:]))\n','encgo.new',r'^builtin 0 '),
 'initPredefined does not mark the tables of the encoder as predefined':('encgo/new.go','	enc.preDefined = true\n','','encgo.new',r'^builtin 0 '),
 'init gives a new encoder no table for the block before':('encgo/new.go','		ofPrev = &fseEncoder{}\n','','encgo.new',r'^False$'),
 'init asks huff0 for codes of 12 bits':('encgo/new.go','WantLogLess: 4','WantLogLess: 4, TableLog: 12','encgo.new',r'^huffReady '),
 'the last sequence of a block is written twice':('encgo/stream.go','	seq--\n','','encgo.stream',r'^\(sq\.len - 1\)\.toInt = '),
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
 'compress reuses a table that has no code for a symbol':('packgo/pack.go','			} else if s.prevTable[i].nBits == 0 {\n				reuse = false\n','','packgo.small',r'^topping '),
 'compress looks for a table to reuse with ReusePolicyNone':('packgo/pack.go','	if s.Reuse == ReusePolicyNone {\n','	if s.Reuse == ReusePolicyNone && s.srcLen == 0 {\n','packgo.whole',r'.'),
 'compress keeps the old table when the new one was used':('packgo/pack.go','before, slices.Clone(s.cTable), nil\n','before, slices.Clone(before), nil\n','packgo.whole',r'.'),
 'RestorePrevTable goes back to a table that a second try has dropped':('packgo/pack.go','	s.oldTable, s.prevTable, s.cTable = before, slices','	_ = before\n	s.oldTable, s.prevTable, s.cTable = slices.Clone(s.prevTable), slices','packgo.whole',r'.'),
 'compress returns output that is as long as its input':('packgo/pack.go','	if len(s.Out) >= wantSize {\n		s.OutTable = nil\n		return nil, false, ErrIncompressible\n	}\n','','packgo.whole',r'.'),
 'compressReused returns output that is as long as its input':('packgo/pack.go','	if len(s.Out) >= wantSize {\n		return nil, false, ErrIncompressible\n','	if len(s.Out) > wantSize {\n		return nil, false, ErrIncompressible\n','packgo.pack',r'.'),
 'compress returns ErrUseRLE for input with two symbols':('packgo/pack.go','	if maxCount >= len(in) {\n','	if maxCount >= len(in)-1 {\n','packgo.whole',r'.'),
 'prepare keeps the counts of the last call':('packgo/pack.go','	if s.clearCount && s.maxCount == 0 {\n','	if s.clearCount && s.maxCount == 0 && s.symbolLen > 1 {\n','packgo.pack',r'.'),
 'optimalTableLog sets a limit that is too low':('packgo/pack.go','	if minBits > tableLog {\n		tableLog = minBits\n','	if minBits > tableLog {\n		tableLog = minBits - 1\n','packgo.small',r'.'),
 'RestorePrevTable never says that there is a table':('packgo/pack.go','	return s.Reuse != ReusePolicyNone && len(s.prevTable) > 0\n','	return false\n','packgo.call',r'^False$'),
 'RestorePrevTable forgets the table log':('packgo/pack.go','slices.Clone(s.oldTable), s.oldTableLog, nil\n','slices.Clone(s.oldTable), s.prevTableLog, nil\n','packgo.call',r'.'),
 'fse writes the last two states the wrong way round':('fencgo/compress.go','	c2.flush(bw, s.actualTableLog)\n	c1.flush(bw, s.actualTableLog)\n','	c1.flush(bw, s.actualTableLog)\n	c2.flush(bw, s.actualTableLog)\n','fencgo.compress',r'^flushed '),
 'huffSort gives each count to the next symbol':('treego/tree.go','makeNodeElt(c, byte(n))','makeNodeElt(c, byte(n+1))','treego.sort',r'^sorting '),
 'setMaxHeight pays back twice as much as it does':('treego/tree.go','totalCost -= 1 << (nBitsToDecrease - 1)','totalCost -= 1 << nBitsToDecrease','treego.height',r'^paying '),
 'setMaxHeight leaves what it has paid too much':('treego/tree.go','		for totalCost < 0 { /*','		for false && totalCost < 0 { /*','treego.height',r'^(levelled|paying) '),
 'buildCTableLog gives the root one bit':('treego/tree.go','s.nodes[nodeRoot].setNbBits(0)','s.nodes[nodeRoot].setNbBits(1)','treego.tree',r'^falling '),
 'buildCTableLog gives two symbols the same code':('treego/tree.go','valPerRank[nbits] = v + 1','valPerRank[nbits] = v','treego.tree',r'^valued '),
 'buildCTableLog begins the codes of a length too high':('treego/tree.go','			min >>= 1\n','','treego.tree',r'^starting '),
}
SLOW={
 'fse wipes its input when nothing reads it any more':('fsego/fse.go','\n	return s.Out, nil\n}','\n	b[0] = 0\n	return s.Out, nil\n}','fsego.main',r'^eq '),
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
 'initPredefined swaps two probabilities between the tables of the decoder and the encoder':('zstd/fse_predefined.go','			// Create encoder as well\n','			f.norm[0], f.norm[1] = f.norm[1], f.norm[0]\n			// Create encoder as well\n'),
 'compress of fse writes one more bit when its loops have left nothing of the input':('fse/compress.go','	// Flush final state.\n','	if len(src) == 0 {\n		s.bw.addBits16NC(1, 1)\n	}\n	// Flush final state.\n'),
 'a match finder changes a predefined table':('zstd/enc_best.go','	ofTT, mlTT := fsePredefEnc[tableOffsets]','	fsePredefEnc[tableOffsets].ct.symbolTT[0].outBits = 1\n	ofTT, mlTT := fsePredefEnc[tableOffsets]'),
 'NewWriter does not make the predefined tables':('zstd/encoder.go','(*Encoder, error) {\n	initPredefined()\n','(*Encoder, error) {\n'),
 'loadDict keeps the bytes of the caller as the content of the dictionary':('zstd/dict.go','\td.content = make([]byte, br.remain())\n\tcopy(d.content, br.unread())\n','\td.content = br.unread()\n'),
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
 'compress makes the next table in the memory of the old one':('huff0/compress.go','s.cTable, s.oldTable[:0]\n','s.cTable, s.oldTable[:0]\n	s.cTable = s.prevTable[:0]\n'),
 'optimalTableLog gives the next table the memory of the old one':('huff0/compress.go','	s.actualTableLog = tableLog\n}','	s.actualTableLog = tableLog\n	s.cTable = s.prevTable\n}'),
 'compress makes a table while it reuses the old one':('huff0/compress.go','		s.Out, err = compressor(in)\n		s.cTable = keepTable\n','		s.Out, err = compressor(in)\n		_ = s.buildCTable()\n		s.cTable = keepTable\n'),
 'Compress1X changes its output through the Scratch':('huff0/compress.go','	return compress(in, s, s.compress1X)\n','	out, reUsed, err = compress(in, s, s.compress1X)\n	if err == nil {\n		s.Out[0]++\n	}\n	return out, reUsed, err\n'),
 'estTableSize drops the table that it looks at':('huff0/huff0.go','			sz += 1 + len(b)\n','			s.cTable = nil\n			sz += 1 + len(b)\n'),
 'EstimateSizes changes the literals that it looks at':('huff0/compress.go','	tableSz, dataSz, reuseSz = -1, -1, -1\n','	tableSz, dataSz, reuseSz = -1, -1, -1\n	in[0]++\n'),
 'buildCTableLog changes a code after it has made it':('huff0/compress.go','		valPerRank[nbits] = v + 1\n	}\n','		valPerRank[nbits] = v + 1\n	}\n	t[0].nBits = 1\n'),
 'fse.Compress changes its output through the bit writer':('fse/compress.go','\ts.Out = s.bw.out\n','\ts.Out = s.bw.out\n\ts.bw.out[0]++\n'),
 'fse.Compress changes its input while it writes the stream, and changes it back':('fse/compress.go','\terr = s.compress(in)\n','\tx := s.br.b[0]\n\ts.br.b[0] = s.br.b[1]\n\terr = s.compress(in)\n\ts.br.b[0] = x\n'),
 'executeSimple changes its output through another name':('zstd/seqdec_asm.go','\ts.out = out\n','\tif t > 0 {\n\t\ts.out[0]++\n\t}\n\ts.out = out\n'),
 'the buildDtable of fse changes a probability while it reads them':('fse/decompress.go','\t\tfor ss, v := range s.norm[:s.symbolLen] {\n','\t\tfor ss, v := range s.norm[:s.symbolLen] {\n\t\t\tif ss > 0 {\n\t\t\t\ts.norm[ss]--\n\t\t\t}\n\t\t\tif ss+1 < int(s.symbolLen) {\n\t\t\t\ts.norm[ss+1]++\n\t\t\t}\n'),
 'genCodes takes another code where it only seems to look for a bug':('zstd/blockenc.go','\t\tif debugAsserts && v > maxOffsetBits {\n','\t\tif debugAsserts && v > maxOffsetBits || v == 5 {\n\t\t\tv = 4\n\t\t}\n\t\tif debugAsserts && v > maxOffsetBits {\n'),
 'Histogram marks the table as one that is used again':('zstd/fse_encoder.go','\treturn &s.count\n','\ts.reUsed = true\n\treturn &s.count\n'),
 'zstd changes its table of codes when a program starts':('zstd/seqenc.go','const maxLLCode = 35\n','const maxLLCode = 35\n\nfunc init() { llCodeTable[16] = 17 }\n'),
 'encodeBlock changes a state table that the loop has as a copy':('zstd/blockenc.go','	seqs := b.sequences\n	for seq >= 0 {\n','	seqs := b.sequences\n	llEnc.ct.stateTable[0] = 0\n	for seq >= 0 {\n'),
 'a match finder says where encode must split a block':('zstd/enc_ultra.go','	e.resetBase(d, singleBlock)\n','	e.resetBase(d, singleBlock)\n	e.blk.testCuts = []int{1}\n'),
 'a match finder begins a file with the tables of the file before':('zstd/enc_best.go','	e.resetBase(d, singleBlock)\n',''),
 'a match finder has a window of its own':('zstd/enc_best.go','func (e *bestFastEncoder) Reset(','func (e *bestFastEncoder) WindowSize(size int64) int32 {\n	return 1024\n}\n\nfunc (e *bestFastEncoder) Reset('),
 'a match finder marks each block as the last one when it is reset':('zstd/enc_best.go','	e.resetBase(d, singleBlock)\n','	e.resetBase(d, singleBlock)\n	e.blk.last = true\n'),
 'a block can be longer than the window':('zstd/encoder_options.go','		if o.blockSize > o.windowSize {\n','		if o.blockSize > 2*o.windowSize {\n'),
 'a new encoder asks huff0 for a table that zstd cannot read':('zstd/blockenc.go','&huff0.Scratch{WantLogLess: 4}\n','&huff0.Scratch{WantLogLess: 4, TableLog: 12}\n'),
 'EncodeAll starts the checksum in the middle of the input':('zstd/encoder.go','			_, _ = enc.CRC().Write(todo)\n','			enc.CRC().Reset()\n			_, _ = enc.CRC().Write(todo)\n'),
 'popOffsets goes back to the offsets that a file starts with':('zstd/blockenc.go','\tb.recentOffsets = b.prevRecentOffsets\n','\tb.recentOffsets = b.startReps\n'),
 'the estimates change what the encoder has':('zstd/blockenc.go','	n := len(lits)\n	rawSize := n + 1\n','	n := len(lits)\n	b.litEnc.Reuse = huff0.ReusePolicyAllow\n	rawSize := n + 1\n'),
 'the state that encode keeps shares a table with the encoder':('zstd/fse_encoder.go','	s.ct.stateTable = append(ct.stateTable[:0], o.ct.stateTable...)\n','	s.ct.stateTable = o.ct.stateTable\n'),
 'encodeBlock changes what huff0 returns before it has added it to the block':('zstd/blockenc.go','		b.output = append(b.output, out...)\n','		out[len(out)-1]++\n		b.output = append(b.output, out...)\n'),
 'zstd always takes the predefined tables':('zstd/zstd.go','const forcePreDef = false','const forcePreDef = true'),
 'the loop for small blocks of four streams changes its input':('huff0/decompress.go','\t\treturn d.decompress4X8bitExactly(dst, src)\n\t}\n','\t\treturn d.decompress4X8bitExactly(dst, src)\n\t}\n\tsrc[0]++\n'),
 'fse.Decompress skips the first byte of its input':('fse/fse.go','\ts.br.init(in)\n','\ts.br.init(in[1:])\n'),
 # Not in the source, but in what is written by hand for go2lean: things that a contract could use without a reader seeing that.
 'a definition for contracts is in a file of its own':('proofs/go/decgo/aux.go','','package decgo\n\n//lean:def True\nfunc weak(s sequenceDecs) bool { return true }\n'),
 'a definition of helpers.go says that it is in contracts.go':('proofs/go/decgo/helpers.go','package decgo\n','package decgo\n\n//line contracts.go:200\n'),
 'helpers.go has a variable':('proofs/go/decgo/helpers.go','package decgo\n','package decgo\n\n/**/ var bound = [1]int{7}\n'),
 'helpers.go has a function that is no word for contracts':('proofs/go/decgo/helpers.go','package decgo\n','package decgo\n\nfunc pick[T any](x T) T { return x }\n'),
}
# Writes to the input of a decoder, or to huff0's histogram through a second name: (a file, its code, what is there instead, the package that go2lean must refuse).
CLOSE='func (b *%s) close() error {\n'
WIPES={
 'Decompress1X wipes its input when the last loop ends':('huff0/bitreader.go',CLOSE%'bitReaderShifted',CLOSE%'bitReaderShifted'+'\tclear(b.in)\n','huffgo'),
 'Decompress1X wipes its input before it returns an error':('huff0/decompress_asm.go','\t\t\tbr.close()\n\t\t\treturn nil, ErrMaxDecodedSizeExceeded\n','\t\t\tsrc[0] = 0\n\t\t\tbr.close()\n\t\t\treturn nil, ErrMaxDecodedSizeExceeded\n','huffgo'),
 'Decompress1X changes its input for a moment':('huff0/decompress_asm.go','\tdst = dst[:maxDecodedSize]\n','\tdst = dst[:maxDecodedSize]\n\tsrc[0]++\n\tsrc[0]--\n','huffgo'),
 'Decompress4X writes to the sizes of the streams when it has read them':('huff0/decompress_asm.go','\terr := br[3].init(src[start:])\n','\terr := br[3].init(src[start:])\n\tsrc[0] = 0\n','huffgo'),
 'Decompress4X writes to its input through one of its readers':('huff0/decompress_asm.go','\terr := br[3].init(src[start:])\n','\terr := br[3].init(src[start:])\n\tbr[3].in[0] = 0\n','huffgo'),
 'ReadTable wipes the first byte of its input':('huff0/decompress.go','\tiSize := in[0]\n','\tiSize := in[0]\n\tin[0] = 0\n','huffgo'),
 'ReadTable changes what follows the table':('huff0/decompress.go','\treturn s, in, nil\n','\tif len(in) > 0 {\n\t\tin[0] = 0\n\t}\n\treturn s, in, nil\n','huffgo'),
 'fse.Decompress wipes its input before it reads the stream':('fse/decompress.go','\terr = s.buildDtable()\n','\tb[0] = 0\n\terr = s.buildDtable()\n','fsego'),
 'the byte reader of fse wipes what it has read':('fse/bytereader.go','func (b *byteReader) advance(n uint) {\n','func (b *byteReader) advance(n uint) {\n\tb.b[b.off] = 0\n','fsego'),
 'the bit reader of fse wipes its input when it is done':('fse/bitreader.go',CLOSE%'bitReader',CLOSE%'bitReader'+'\tclear(b.in)\n','fsego'),
 'the bit reader of zstd wipes its input when it is done':('zstd/bitreader.go',CLOSE%'bitReader',CLOSE%'bitReader'+'\tclear(b.in)\n','decgo'),
 'the bit reader of zstd changes its input when it starts':('zstd/bitreader.go','\tb.cursor = len(in)\n','\tb.cursor = len(in)\n\tin[0] = 0\n','decgo'),
 'buildCTable forgets a symbol through a second name for the histogram':('huff0/compress.go','	return s.buildCTableLog()\n}','	h := s.count[:s.symbolLen]\n	h[0] = 0\n	return s.buildCTableLog()\n}','packgo'),
 'estimateSize changes the histogram that it gets':('huff0/huff0.go','func (c cTable) estimateSize(hist []uint32) int {\n','func (c cTable) estimateSize(hist []uint32) int {\n	h := hist\n	h[0] = 0\n','packgo'),
 'cState.flush clears the state table, which is that of the encoder':('zstd/fse_encoder.go','	c.bw.addBits16NC(c.state, tableLog)\n','	c.bw.addBits16NC(c.state, tableLog)\n	clear(c.stateTable)\n','encgo'),
 'setBits clears the list that it gets, which is a table of zstd':('zstd/fse_encoder.go','func (s *fseEncoder) setBits(transform []byte) {\n','func (s *fseEncoder) setBits(transform []byte) {\n	if len(transform) > 0 {\n		transform[0] = 0\n	}\n','encgo'),
 'decode wipes the literals, which can be the input':('zstd/seqdec_asm.go','\tif ctx.litRemain < 0 {\n','\tclear(s.literals)\n\tif ctx.litRemain < 0 {\n','decgo'),
}
def planted(f,a,b,pkg=None):
    """What annotate.py says with a mistake in the shipped code, in a copy of it, or go2lean about the package pkg."""
    with tempfile.TemporaryDirectory() as T:
        for d in ('zstd','huff0','fse','internal/le'):
            os.makedirs(f'{T}/{d}')
            for g in glob.glob(f'{PROOFS}/../{d}/*.go'): shutil.copy(g,f'{T}/{d}')
        for d in PACKAGES:
            os.makedirs(f'{T}/proofs/go/{d}')
            for g in ('contracts.go','helpers.go'): shutil.copy(f'{d}/{g}',f'{T}/proofs/go/{d}')
        shutil.copy('annotate.py',f'{T}/proofs/go'); t=open(f'{T}/{f}').read() if os.path.exists(f'{T}/{f}') else ''
        if t.count(a)!=1: die('no place for the mistake:',f,a)
        open(f'{T}/{f}','w').write(t.replace(a,b)); r=run(sys.executable,'-I','annotate.py',cwd=f'{T}/proofs/go')
        if pkg and not r.returncode:
            for g in ('go.mod','lakefile.toml'): shutil.copy(g,f'{T}/proofs/go/{g}')
            r=run(os.path.join(HERE,'.lake/go2lean.bin'),'gen','./'+pkg,cwd=f'{T}/proofs/go')
        return r.returncode,(r.stdout+r.stderr).strip()
def beside(s,ask):
    """What `ask` says when there is a module Planted with the text s."""
    o='.lake/build/lib/lean/Planted.olean'
    try:
        with tempfile.TemporaryDirectory() as T:
            open(T+'/Planted.lean','w').write(s); must('lean','lake','env','lean','--root='+T,'-o',os.path.abspath(o),T+'/Planted.lean')
        return ask()
    finally:
        if os.path.exists(o): os.unlink(o)
if '--mistakes' in sys.argv or '--all-mistakes' in sys.argv:
    bad=0; open('.lake/mistake.log','w').close()
    c,o=planted('zstd/seqdec_amd64.go','package zstd\n','package zstd\n')
    if c: die('annotate.py stops without a mistake:',o)
    for p in sorted({x[3] for x in WIPES.values()}):
        c,o=planted('zstd/seqdec_amd64.go','package zstd\n','package zstd\n',p)
        if c: die('go2lean stops without a mistake:',o)
    for n,x in {**SOURCE,**WIPES}.items():
        c,o=planted(*x); ok=c==1 and re.match(r'go2lean gen: (?:go list: # \S+\n)?\S+\.go:\d+:\d+: (?:unsupported: |\S+ undefined )' if x[3:] else 'FAIL: annotate.py:',o); print('mistake in the source','caught:' if ok else 'MISSED:',n,'\n   ',o.split('\n')[0][:190]); bad+=not ok
    # What a claim must not be made of: a definition or a trusted contract of helpers.go, a definition of Bridge or of the proofs of the assembly.
    for x,w in {'zstdgo.fseDecoder.fillDtable.trusted':'not in contracts.go','huffgo.looped':'not in contracts.go','Zstd.Dec.In.Few':'in Bridge.DecSpec','Zstd.Fse.Post':'in Zstd.Fse.Contract'}.items():
        k,o=trusted(x); ok=not k and re.search(re.escape(w)+'.*'+re.escape(x),o); print('mistake in what is trusted','caught:' if ok else 'MISSED:',x); bad+=not ok
    # What a file outside TCB must not have, because it changes what a trusted text means: (the file, a definition that a claim uses then, what the check must say).
    for n,(s,x,w) in {
     'a second name for a trusted definition, which TCB/Call/Dec.lean would find first':('import Zstd.TCB.Memory\nnamespace decgo.Dec\nexport Zstd.Sync (frame)\nend decgo.Dec\n',[],'something of Lean.aliasExtension'),
     'min gives its first argument':('macro_rules | `(min $a:ident 131072) => `($a)\n',[],'a macro or an elaborator for'),
     'a macro of its own for terms':('macro "limit!" : term => `(131072)\n',[],'new syntax for a term: termLimit!'),
     'an instance of the library goes before others':('attribute [instance high] instMinNat\n',[],'an instance of another file'),
     'a coercion adds one to the length of a list, which go2lean does not notice':('instance (priority := high) (l : List (BitVec 8)) : CoeT Nat l.length Int := ⟨Int.ofNat (l.length + 1)⟩\n',[],'an instance of CoeT'),
     'every if in a do block is true':('import Lean\nopen Lean Elab Do\n@[doElem_elab Lean.Parser.Term.doIf] def always : DoElab := fun _ _ => throwUnsupportedSyntax\n',[],'something of Lean.Elab.Do.doElemElabAttribute'),
     'a function in the place of one of the library':('def next (n : Nat) : Nat := n + 1\n@[csimp] theorem next_eq : @Nat.succ = @next := rfl\n',[],'something of Lean.Compiler.CSimp.ext'),
     'a definition with the name of a listing':('import Zstd.AMD64.Dec\ndef Zstd.AMD64.dec.limit : Nat := 1000\n',['Zstd.AMD64.dec.limit'],'to be trusted, but in Planted: Zstd.AMD64.dec.limit')}.items():
        k,out=beside(s,lambda:trusted(*x,mods=['Planted']))
        ok=not k and w in out; print('mistake in what is trusted','caught:' if ok else 'MISSED:',n); bad+=not ok
    # As go2lean writes the contract of a new function, `//lean:ensures result == 7`.
    k,out=beside('import decgo.decgo_gen\nopen Std.WP\nabbrev decgo.seven.spec : Prop := ∀ b, ⦃ True ⦄ decgo.bitReader.remain b ⦃ fun result => result.toNat = 7 ⦄\n',lambda:audit('Planted'))
    ok=not k and 'nobody proves the contract of decgo.seven' in out; print('mistake in what is proved','caught:' if ok else 'MISSED:','a new contract without a proof'); bad+=not ok
    for n,(f,a,b,m,w) in {**MISTAKES,**(SLOW if '--all-mistakes' in sys.argv else {})}.items():
        p=f; d=os.path.dirname(f); s=open(p).read()
        if s.count(a)!=1: die('no place for the mistake:',n)
        open(p,'w').write(s.replace(a,b))
        try:
            generate(d); r=build(m); o=r.stdout+r.stderr
            goals=re.findall(r'^⊢ (.*(?:\n[ ]+.*)*)',o,re.M)  # a goal can go on, indented, on the next lines
            goals+=re.findall(r'is expected to have type\n((?:  .*\n)+)',o)  # what a step of a contract's proof needs
            goals+=re.findall(r'^a possible counterexample may satisfy the constraints\n((?:[ ]+.*\n|where\n)*)',o,re.M)  # what omega leaves
            goals+=re.findall(r'proved that the proposition\n((?:  .*\n)+)is false',o)  # what decide refutes
            ok=r.returncode and any(re.search(w,re.sub(r'\s+',' ',g).strip()) for g in goals) and re.search(r'error: '+re.escape(m.replace('.','/'))+r'\.lean',o) and not re.search(r'error: \S*(_gen|_proofs|lemmas)\.lean',o)
            print('mistake','caught:' if ok else 'MISSED:',n,'\n   open:','; '.join(sorted({re.sub(r'\s+',' ',g)[:110] for g in goals})[:3])); bad+=not ok
            if not ok: print(o[-1500:])
            open('.lake/mistake.log','a').write(f'== {n}\n{o}\n')
        finally: open(p,'w').write(s); generate(d)
    if bad: die(bad,'mistakes were not caught')
print('ok')
