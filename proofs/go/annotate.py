#!/usr/bin/env python3
"""Writes zstdgo/{fse,bytereader,tables}.go, huffgo/{bitreader,decompress,table}.go, decgo/{decode,execute,sync,start}.go and encgo/{encode,ctable}.go: the Go code of zstd and huff0
that is proved, with contracts and loop invariants as comments.

The code is copied by name, so it can't fall behind. The cuts list every piece of it that is left out or changed. An anchor that the code no
longer has stops the script. What fills in a context and the call that gets it are one piece, so that nothing can move or come between them."""
import glob,hashlib,os,re,subprocess,sys
HERE=os.path.dirname(os.path.abspath(__file__)); ROOT=os.path.join(HERE,'../..')
HEAD='// Made by annotate.py from %s. Do not edit.\n\npackage %s\n\n'
def die(*a): print('FAIL: annotate.py:',*a); sys.exit(1)
def lean(s,ind=''): return ''.join(f'{ind}//lean:{l}\n' for l in s.split('\n'))
# A file that Go always builds, or always for assembly on amd64 and arm64: no other file can then have the same function for some system or tag.
BUILT=(None,'//go:build (amd64 || arm64) && !noasm && gc')
# What gives the model a copy, where Go has a second name for the memory: a cut that puts in a new helper of this kind must name it here. Left out are the uses that only read: a loop
# over the copy, because the loop's invariant says that the memory itself stays as it is, and estimateSize, because go2lean refuses a write to what it gets.
COPIES=re.compile(r'(?<!range )(?<!estimateSize\()\b(?:lone|clone|front|weights|head|headCount|counts|table|apart|slices\.Clone)\(')
class Package:
    """The code of a package in `dir`, for the package `name` here.
    cuts: (a piece of the code, what stands in its place, why)
    loops: (a line of the code, the comments before it), and a third part if several loops begin like that
    contracts: how a function begins, and the comments before it"""
    written={}
    def __init__(p,name,dir,files,cuts,loops,contracts):
        p.name,p.dir,p.cuts,p.loops,p.contracts=name,dir,cuts,loops,contracts; p.used=set(); Package.written.setdefault(name,set())
        p.src=[(f,open(os.path.join(ROOT,dir,f)).read()) for f in files or sorted(map(os.path.basename,glob.glob(os.path.join(ROOT,dir,'*.go')))) if not f.endswith('_test.go')]
        p.all=[(os.path.basename(f),open(f).read()) for f in sorted(glob.glob(os.path.join(ROOT,dir,'*.go'))) if not f.endswith('_test.go')]
    def find(p,rx,what):
        m=[(f,s,x) for f,s in p.src for x in re.finditer(rx,s,re.M)]
        if len({x.group(0) for _,_,x in m})!=1: die(p.dir,'has',len(m),'of',what)
        if not any((re.findall(r'^//go:build.*$',s,re.M) or [None])[0] in BUILT and not re.search(r'_(amd64|arm64|linux|darwin|windows|\w*bsd|android|ios)\.go$',f) for f,s,_ in m): die(m[0][0],'has',what,'but Go does not always build that file')
        return m[0][2]
    def const(p,n): return '\t'+p.find(r'^(?:const|\t)\s*('+n+r'\s+(?:tableIndex\s+)?= .*)$','the constant '+n).group(1)
    def line(p,x): return p.find('^'+x+'.*$',x).group(0)
    def fields(p,t,names):
        """These fields of a struct."""
        return '\n'.join(re.search(rf'^\t{n}\s.*$',p.find(rf'^type {t} struct \{{\n(?:.*\n)*?\}}',t).group(0),re.M).group(0) for n in names)
    def cut(p,t):
        for a,b,_ in p.cuts:
            if a in t: t=t.replace(a,b); p.used.add(a)
        return t
    def decl(p,x):
        """A declaration with a body, and its doc comment. If a cut gives it a copy of memory, SHARED or TRUSTED must have it."""
        t=p.find(r'^(?://.*\n)*'+re.escape(x)+r'(?:.*\{\n(?:.*\n)*?\}|.*)$',x).group(0)+'\n'; c=p.cut(t); has=[k for f,s in p.src if t in s for k in (*SHARED.get(f'{p.dir}/{f}',()),*TRUSTED.get(f'{p.dir}/{f}',()))]
        if len(COPIES.findall(c))>len(COPIES.findall(t)) and x not in has and '' not in has: die(p.dir,f'has memory with two names in "{x}", where the model gets a copy. Read it, and list it in SHARED.')
        return c
    def fn(p,x):
        t=p.decl(x)
        for a,c,*each in p.loops:
            if t.count('\n'+a+'\n')==1 or each and a in t: t=t.replace('\n'+a+'\n','\n'+lean(c,re.match(r'\t*',a).group(0))+a+'\n'); p.used.add(a)
        if x in p.contracts:
            i=t.index(p.cut(x)); t=t[:i]+('//\n' if i else '')+lean(p.contracts[x])+t[i:]
        return t
    def piece(p,a,b):
        """The lines from a, with the comments of the loops, to the line before b."""
        t=p.find('^'+re.escape(a)+r'(?:.*\n)*?(?='+re.escape(b)+')',a).group(0); c=p.cut(t)
        if len(COPIES.findall(c))>len(COPIES.findall(t)) and not any(t in x for f,s in p.src for k in SHARED.get(f'{p.dir}/{f}',()) for x in re.findall('^'+re.escape(k)+r'(?:.*\n)*?\}$',s,re.M)): die(p.dir,f'has memory with two names behind "{a}", where the model gets a copy. Read it, and list it in SHARED.')
        t=c
        for a,c,*_ in p.loops:
            if t.count(a+'\n')==1: t=t.replace(a+'\n',lean(c,re.match(r'\t*',a).group(0))+a+'\n'); p.used.add(a)
        return t
    def write(p,file,*parts):
        t=subprocess.run(['gofmt'],input=HEAD%(p.dir,p.name)+'\n'.join(parts),capture_output=True,text=True,check=True).stdout
        open(os.path.join(HERE,p.name,file),'w').write(t); p.written[p.name].add(file)
    def done(p):
        h=os.path.join(HERE,p.name,'helpers.go'); h=open(h).read() if os.path.exists(h) else ''
        code=re.sub(r'//.*','','\n'.join(open(f).read() for f in glob.glob(os.path.join(HERE,p.name,'*.go')) if not f.endswith('helpers.go') and (os.path.basename(f) in p.written[p.name] or not open(f).read().startswith('// Made by annotate.py'))))  # not what an older run has left
        for doc,x in re.findall(r'^((?://.*\n)*)func (.*)$',h,re.M):
            if not re.search(r'^//lean:(?:def|trusted)\b',doc,re.M): die(p.name,f'has "{x}" in helpers.go, which is not a word for contracts, so it could stand in the place of code. Move it to contracts.go: a reader has to compare it with that code.')
        for doc,recv,x in re.findall(r'^((?://.*\n)*)func (\([^)]*\) )?(\w+)\(',h,re.M):
            # If its contract is trusted, check.py asks for a proof of it.
            if '//lean:trusted' not in doc and re.search((r'\.' if recv else r'(?<![\w.])')+x+r'\(',code): die(p.name,f'has "{x}" of helpers.go in the place of code, or in what stands there. Move it to contracts.go: a reader has to compare it with that code.')
        for m in re.finditer(r'^.*\b(debug[A-Z]\w*).*$',code,re.M):
            if not re.search(rf'^(?:const |\t){m.group(1)}\s+= ',code,re.M): die(p.dir,'has code for debugging that no cut takes out, so Go may run it:\n'+m.group(0).strip())
        # The model takes arrays that are variables as constants.
        names=dict.fromkeys(re.findall(r'^(?:var |\t)(\w+)\s+= \[',code,re.M)); lists='llBitsTable' in names
        for n in [*names]+['bitTables']*lists:
            own=0
            for f,s in p.all:
                for l in re.sub(r'/\*[\s\S]*?\*/|//.*','',s).split('\n'):
                    if re.match(rf'(?:var |\t){n}\s+= \[',l): own+=1; continue
                    if lists and l=='\tbitTables = [3][]byte{tableLiteralLengths: llBitsTable[:], tableOffsets: nil, tableMatchLengths: mlBitsTable[:]}': continue
                    for m in re.finditer(rf'(?<![\w.]){n}\b',l):
                        a,b=l[:m.start()],l[m.end():]
                        if a.endswith('.setBits(') and re.fullmatch(r'\[\w\]\)' if n=='bitTables' else r'\[:\]\)',b): continue  # setBits promises that the list stays
                        if n=='bitTables' or re.search(r'(?<![\w)\]])&$',a) or not re.match(r'\[[^\[\]:]*\]',b) or re.search(r'(?<![=!<>:])=(?!=)|<<=|>>=|\+\+|--',b): die(f'{p.dir}/{f} does more with "{n}" than read an entry of it, and the model takes it as a constant:\n'+l.strip())
            if own>1: die(p.dir,f'sets "{n}" {own} times, and the model takes it as a constant')  # fencgo has code of two packages
        for a in [c[0] for c in p.cuts]+[l[0] for l in p.loops]:
            if a not in p.used: die(p.dir,'no longer has this, or has it twice:\n'+a)
        if '-v' in sys.argv:
            for w in dict.fromkeys(w for _,_,w in p.cuts): print(f'{p.name}, changed:',w)

# The Go code that go2lean does not see and the proofs trust: it fills in a context for the assembly, chooses the function for the processor, loads,
# or is a function that a cut leaves out.
# A change of it stops here, so that somebody reads it: see "What is trusted" in README.md. The numbers are hashes of the file's //go:build line and the code without its doc comment.
TRUSTED={
 'zstd/blockenc.go':{'func (b *blockEnc) init(':'60227bdf1c13292d','func (b *blockEnc) reset(':'e0f4c19a21a8f480','func (b *blockEnc) initNewEncode(':'91b92a6d9a67e1bb','func (b *blockEnc) pushOffsets(':'3356011dac4178d8','func newBlockSplit(':'54da20e8f109fd84','func (b *blockEnc) estLits(':'aec2578eb2545f19','func (b *blockEnc) estSeqs(':'f4d648ea2e19bd43'},
 'zstd/encoder.go':{'func (e *Encoder) EncodeAll(':'7868af0a63535ce9'},
 'zstd/encoder_options.go':{'func (o encoderOptions) encoder(':'f252c402f4aeaa75','func (o *encoderOptions) setDefault(':'894b70f45e6d4350','func WithWindowSize(':'5e7998b25facf388','func WithEncoderPadding(':'64f504c93b15e9e7','func WithEncoderLevel(':'8105ee7f11e15a71'},
 'zstd/enc_base.go':{'func (e *fastBase) resetBase(':'f4191be0423bbda0','func (e *fastBase) CRC(':'1301b6d36904fe12','func (e *fastBase) Block(':'e42cb447bbd417f7'},
 'zstd/enc_ultra.go':{'func (e *ultraEncoder) WindowSize(':'3dd7599228593fa5'},
 'zstd/dict.go':{'func (d *dict) ID(':'041e592f76b2ed45'},
 'zstd/fse_predefined.go':{'func initPredefined(':'5d9dc631cef5dd01'},
 'zstd/fse_encoder.go':{'func (s *fseEncoder) copyFrom(':'5d509d07248c9edc','func (s *fseEncoder) Histogram(':'32494fde6b81e3db'},
 'zstd/fse_decoder_asm.go':{'type buildDtableAsmContext struct':'74be6e6abc9b5160','func (s *fseDecoder) fillDtable(':'760311d975895044'},
 'zstd/seqenc_asm.go':{'type seqEncCtx struct':'30a95fb7fb250f05','func encodeSeqsChunk(':'df2584c8ebb183cf'},
 'zstd/seqenc_amd64.go':{'func encodeSeqsAsm(':'3582b5868bb0f4d5'},
 'zstd/seqenc_arm64.go':{'func encodeSeqsAsm(':'00dd98155d94c3dc'},
 'zstd/seqdec_asm.go':{'type decodeAsmContext struct':'c19255bac585ca89','type decodeSyncAsmContext struct':'6d5ee77f6076aa5e','type executeAsmContext struct':'1097f4a9af86f1cf'},
 'zstd/seqdec_amd64.go':{'func decodeAsm(':'ad7f6e63889484ea','func decodeSyncAsm(':'0816106916fe99a6','func executeSimpleAsm(':'ad390d571a085aeb'},
 'zstd/seqdec_arm64.go':{'func decodeAsm(':'1cb31024f1a724a8','func decodeSyncAsm(':'38f639f033d341a3','func executeSimpleAsm(':'216ede3ff3227ff6'},
 'huff0/decompress_asm.go':{'type decompress1xContext struct':'d5ad5cbe692f396b','type decompress4xContext struct':'9548e852c555dce0'},
 'huff0/decompress_amd64.go':{'func decompress1x_4b_main_loop_asm(':'4883e2519019d2db','func decompress1x_8b_main_loop_asm(':'e15325bd334b9c14','func decompress1x_main_loop_asm(':'0e717b356be04af6','func decompress4x_4b_main_loop_asm(':'44489a1eb7bfb094','func decompress4x_8b_main_loop_asm(':'bf47945fe3a39b59','func decompress4x_main_loop_asm(':'813e7c458a84bea7'},
 'huff0/decompress_arm64.go':{'func decompress1x_4b_main_loop_asm(':'d34b973032c10040','func decompress1x_8b_main_loop_asm(':'0c9099fc2d69c3c9','func decompress1x_main_loop_asm(':'7d2f41d96b03eee3','func decompress4x_4b_main_loop_asm(':'1669ac812cb8f4ec','func decompress4x_8b_main_loop_asm(':'6326755fcef4c705','func decompress4x_main_loop_asm(':'173b395acc034cee'},
 'huff0/decompress.go':{'func (d *Decoder) decompress4X8bit(':'2d77c4080d81a85b','func (d *Decoder) decompress4X8bitExactly(':'dc0c4a57ef056c8d'},
 'fse/fse.go':{'func (s *Scratch) prepare(':'b598a9f3fa319f67','func (s *Scratch) cleanup(':'a5a5758e0ecf1768'},
 'fse/bytereader.go':{'func (b byteReader) unread(':'826707e66cd8d195'},
 'fse/decompress.go':{'func (s *Scratch) allocDtable(':'9c83e58d74b89f4b'},
 'huff0/huff0.go':{'func (s *Scratch) prepare(':'1682476c735f6b41','func (c cTable) write(':'e2a1588fc840059b','func (c cTable) estTableSize(':'4ac29fa9d76cbeac','func (s *Scratch) minNewSize(':'9062f7ca4976184e','func (s *Scratch) minTableSize(':'bf629fbcebbc94b3','var log2Tab = ':'944fabed29bdc262','func log2Bounds(':'57982700895ee40d'},
 'huff0/compress.go':{'func (s *Scratch) compress1X(':'bda59e9a2e8a8983','func EstimateSizes(':'4a27f16705ca8cc7'},
 'internal/le/unsafe_enabled.go':{'func Load32[':'f983e059d082ec75','func Load64[':'351d7993697fec86','func Store64[':'a596f7e007e5f7a6'},
 'internal/le/unsafe_disabled.go':{'func Load32[':'e509ef218815b4c3','func Load64[':'3bc704f2b0b6eb44','func Store64[':'4cf0cb2a7d7fa88a'},
}
for f,xs in TRUSTED.items():
    s=open(os.path.join(ROOT,f)).read(); tag=''.join(re.findall(r'^//go:build.*\n',s,re.M))
    for x,h in xs.items():
        m=re.findall('^'+re.escape(x)+r'(?:.*\n)*?\}$',s,re.M)
        if len(m)!=1: die(f,'has',len(m),'of',x)
        if (got:=hashlib.sha256((tag+m[0]).encode()).hexdigest()[:16])!=h: die(f'{f}: "{x}" or the //go:build line of the file has changed, and the proofs trust them. Read them with "What is trusted" in README.md. If they are right, the number in annotate.py is now {got}.')

# In these functions Go has more than one name for the same memory, and a cut gives the model a copy for one of them. The model does not see that a write to one changes the other, not
# even for a moment. So here are the names, and a hash of the lines that use them, without comments. A new line stops here, or a change of one, so that somebody reads them again.
# The input of a decoder is not here: the readers have it in the model as in Go, and go2lean checks that nothing writes to it.
SHARED={
 'zstd/fse_decoder.go':{'func (s *fseState) init(':('br|dt','148eab155b974ce0')},
 'zstd/seqdec.go':{'func (s *sequenceDec) init(':('br|fse|dt','7fc13b24ac2ad186'),
  'func (s *sequenceDecs) initialize(':('br|hist|out','ac35716e4f582dcc')},
 'zstd/seqdec_asm.go':{'func (s *sequenceDecs) decode(':('br|in|dt','deab54fd113561b4'),
  'func (s *sequenceDecs) executeSimple(':('out|hist|literals','382b11eb0ae524d6'),
  'func (s *sequenceDecs) decodeSyncSimple(':('br|in|dt|out|hist|dict|literals','fb4d86775cf8d8b8')},
 'zstd/fse_encoder.go':{'func (s *fseEncoder) buildCTable(':('ct|norm','0699dffb8ca07faf'),'func (s *fseEncoder) writeCount(':('out','87c1bdb612dc4eb8'),
  'func (c *cState) init(':('bw|stateTable','b0cd5b8d564951a2')},
 'zstd/bitwriter.go':{'func (b *bitWriter) reset(':('out','00a77efff46da3da')},
 'zstd/encoder.go':{'func (e *Encoder) encodeAll(':('src|dst|blk|enc|fh|oldout','8aa16283e66d669f'),'func (e *Encoder) encodeAllBlocks(':('src|dst|todo|blk|enc','d004938e2da4e10b')},
 'zstd/frameenc.go':{'func (f frameHeader) appendTo(':('tmp|dictIDContent|dst','dbcfe294beb34dbb'),'func skippableFrame(':('dst|r','3989f2b23322a8ec')},
 'zstd/fse_predefined.go':{'func initPredefined(':('enc|bitTables|fsePredefEnc','6793aca60d5099d8')},
 'zstd/dict.go':{'func loadDict(':('b|br','063440c24c9db381')},
 'zstd/seqenc.go':{'func newDictSeqEncoder(':('bitTables|norm|src','59fd871f3734a9e9'),'func (s *seqCoders) seedPrevFromDict(':('seed|dst|src|ct|s|d','639ba6bd8dca1f90'),'func (s *seqCoders) setPrev(':('used|current|prev|prevEnc|c|p','6ce9540cf8536fc5')},
 'zstd/blockenc.go':{'func (b *blockEnc) encodeBlock(':('org|buf|wr|[lm]l|of|(?:ll|of|ml)(?:Enc|Prev|TT|Tab)|fsePredefEnc|seqs|sequences|output|out|literals|litEnc|dictLitEnc','b0cc793c0babec94'),
  'func (b *blockEnc) encodeLits(':('output|out|lits|litEnc|dictLitEnc','9eb56bccb87c223d'),'func (b *blockEnc) encodeRLE(':('output','52af70af4d3c52ac'),
  'func (b *blockEnc) genCodes(':('llEnc|ofEnc|mlEnc|llH|ofH|mlH|seqs|seq','897f2137c0c65d67'),
  'func (b *blockEnc) chooseComp(':('cur|hist|prev|preDef|hdr','ca0bb2eff8a560b7'),
  'func (b *blockEnc) encode(':('b|sp|parts|lits|seqs|pushed|parsed|q|org','3ab46d4c272018cd'),
  'func (b *blockEnc) splitParts(':('b|sp|seqs|cuts|src|q','5f4e1c34f72d09c6')},
 'huff0/decompress_asm.go':{'func (d *Decoder) Decompress4X(':('dst|out','f2f5305d2368287e')},
 'huff0/decompress.go':{'func ReadTable(':('huffWeight|hw|w|b|fse|cTable|prevTable','5c1e4612ce987277')},
 'huff0/huff0.go':{'func (c cTable) appendHeader(':('dst|op|hist|huffWeight|b|fse','1d0651c6fad5f00e'),
  'func (s *Scratch) prepare(':('Out|OutTable|OutData','0b181a369e114eb8'),
  'func (s *Scratch) TransferCTable(':('s|src','c33da20264c5f076'),
  'func (s *Scratch) RestorePrevTable(':('s','4deb2c3caa8606a9')},
 'huff0/compress.go':{'func Compress1X(':('s|out','a189f8a090da442a'),'func Compress4X(':('s|out','65af870869a47ae4'),
  'func compress(':('s|out|compressor|keepTable|prevLen','54917918f502a699'),'func (s *Scratch) compressReused(':('s|out|compressor|keepTable','461ca844512fb8db'),
  'func (s *Scratch) buildCTableLog(':('count|nodes|cTable|t','7520027361212c10'),
  'func (s *Scratch) huffSort(':('count|nodes','10e500c3c78e7533'),
  'func (s *Scratch) setMaxHeight(':('count|nodes','b363781bb4259643'),
  'func (s *Scratch) compress1xDo(':('s|dst|cTable','5b8d617d372b0494'),
  'func (s *Scratch) compress4X(':('src|toDo','0271689d17b87576')},
 'fse/decompress.go':{'func Decompress(':('Out','35bdcf8af58049bd'),
  'func (s *Scratch) buildDtable(':('norm','46a074993b042394'),
  'func (s *Scratch) decompress(':('br|bits|tableSymbol','47437ebef9feeee6')},
 'fse/compress.go':{'func Compress(':('br|Out|bw|count','149115847bc95ae0'),
  'func (s *Scratch) compress(':('br|Out','7b02d8622ef2692f'),
  'func (s *Scratch) writeCount(':('br|Out|count|norm','e90f24e467cd62d8'),
  'func (s *Scratch) buildCTable(':('br|Out|count|ct|norm','0699dffb8ca07faf'),
  'func (s *Scratch) normalizeCount(':('br|Out|count','d62db3ef78e449f8'),
  'func (s *Scratch) normalizeCount2(':('br|Out|count','a3a5d2af41abbca9'),
  'func (s *Scratch) optimalTableLog(':('br|Out|count','a377548286e30a17'),
  'func (s *Scratch) minTableLog(':('br|Out|count','5a232156d74da969'),
  'func (s *Scratch) countSimple(':('br|Out|count','26f1eb0688508c43'),
  'func (s *Scratch) allocCtable(':('br|Out|count|ct','ab0eb5336462eabf')},
 'fse/fse.go':{'func (s *Scratch) Histogram(':('count','2f3b2bfbd1a84d44')},
 'fse/bitwriter.go':{'func (b *bitWriter) reset(':('out','00a77efff46da3da')},
}
for f,xs in SHARED.items():
    s=open(os.path.join(ROOT,f)).read()
    for x,(names,h) in xs.items():
        m=re.findall('^'+re.escape(x)+r'(?:.*\n)*?\}$',s,re.M)
        if len(m)!=1: die(f,'has',len(m),'of',x)
        t='\n'.join(l for l in (re.sub(r'\s*//.*','',l).strip() for l in m[0].split('\n')) if re.search(rf'\b(?:{names})\b',l))
        if (got:=hashlib.sha256(t.encode()).hexdigest()[:16])!=h: die(f'{f}: the lines of "{x}" that say {names} have changed. They share memory, which the proofs do not see. Read them with "What is trusted" in README.md. If they are right, the number in annotate.py is now {got}.')

# zstd's readNCount and buildDtable.
CUTS=[
('	return s.buildDtable(&symbolExtX[t])\n','	return nil\n',"go2lean has no address of an element of a package's variable: readAndBuild makes this call, and gets the address as a parameter"),
]
PRE='go2lean has no sync.Once and no variables of a package that change: each table that initPredefined makes is the result of a function'
FIRST='go2lean has no range over a part of a slice that the loop writes to: the loop counts to the length of the part'
CUTS+=[
('		for i := range tmp[:16] {\n','		for i := range 16 {\n',FIRST),('		for i := range tmp[:32] {\n','		for i := range 32 {\n',FIRST),
('		tmp = make([]baseOffset, 53)\n','		tmp := make([]baseOffset, 53)\n',PRE),('		tmp = make([]baseOffset, maxOffsetBits+1)\n','		tmp := make([]baseOffset, maxOffsetBits+1)\n',PRE),
('				symbolExtX[i][j] = ','				ext[j] = ',PRE),
]
R='b != nil && b.off >= 0 && len(b.b)-b.off >= 4 && len(b.b) < 1<<62'
LOOPS=[
('	for remaining > 1 && charnum <= maxSymbol {',f'''invariant s != nil && {R}
invariant 5 <= s.actualTableLog && s.actualTableLog <= 9 && len(s.norm) == 256 && len(s.dt) == 512 && allowed(t, s.actualTableLog)
invariant filled(s.norm, charnum, gotTotal)
invariant width(threshold, nbBits) && threshold <= remaining && remaining < 2*threshold
invariant 0 <= gotTotal && gotTotal+remaining <= 513
invariant (bitCount <= 7 || len(b.b)-b.off == 4) && bitCount <= 7+64*uint(charnum)
invariant same(old(b).b, b.b) && follows(old(b).b, old(b.off), *s, charnum, charnum, gotTotal, remaining, previous0, b.off, bitCount)
invariant window(b.b, b.off, bitCount, bitStream)
decreases 256 - int(charnum)'''),
('			for (bitStream & 0xFFFF) == 0xFFFF {',f'''invariant {R}
invariant charnum <= n0 && n0 <= 255 && (bitCount <= 7 || len(b.b)-b.off <= 5)
invariant bitCount <= 7+48*uint(charnum)+16*uint(n0)
invariant same(old(b).b, b.b) && follows(old(b).b, old(b.off), *s, charnum, n0, gotTotal, remaining, previous0, b.off, bitCount)
invariant window(b.b, b.off, bitCount, bitStream)
decreases 300 - int(n0)'''),
('			for (bitStream & 3) == 3 {','''invariant run(charnum, n0, bitCount, bitStream, b.b, b.off)
invariant follows(old(b).b, old(b.off), *s, charnum, n0, gotTotal, remaining, previous0, b.off, bitCount)
invariant window(b.b, b.off, bitCount, bitStream)
decreases bitStream'''),
('			for charnum < n0 {','''invariant s != nil && 5 <= s.actualTableLog && s.actualTableLog <= 9 && charnum <= n0 && len(s.dt) == 512 && allowed(t, s.actualTableLog)
invariant filled(s.norm, charnum, gotTotal)
invariant follows(old(b).b, old(b.off), *s, charnum, n0, gotTotal, remaining, false, b.off, bitCount)
decreases int(n0) - int(charnum)'''),
('		for remaining < threshold {','''invariant s != nil && b != nil && taken(t, old(b).b, old(b.off), *s, *b, threshold, nbBits, charnum, gotTotal, remaining, previous0, bitCount)
decreases threshold'''),
('		for i := 1; i <= r; i++ {','''invariant 1 <= i && i <= r+1
decreases r + 1 - i'''),
]
CONTRACTS={
'func (s *fseDecoder) readNCount(':'''requires s != nil && len(s.norm) == 256 && len(s.dt) == 512
requires b != nil && 0 <= b.off && b.off <= len(b.b) && len(b.b) < 1<<62
requires t <= 2
decreases 4-(len(b.b)-b.off)
ensures result == nil ==> b != nil && 0 <= b.off && b.off <= len(b.b) && same(old(b).b, b.b)
ensures result == nil ==> valid(s.norm, s.symbolLen, s.actualTableLog)
ensures result == nil ==> s.symbolLen <= 53 && known(t, s.symbolLen)
ensures result == nil ==> s != nil && len(s.dt) == 512 && allowed(t, s.actualTableLog)
ensures result == nil ==> read(old(b).b, old(b.off), *s, b.off)
ensures result != nil ==> refused(t, old(b).b, old(b.off))''',
'func (s *fseDecoder) buildDtable(':'''requires s != nil && ext != nil && full(*ext) && len(s.dt) == 512 && valid(s.norm, s.symbolLen, s.actualTableLog)
ensures result == nil ==> table(*s, *ext) && most(*s, *ext)
ensures old(s).symbolLen <= 53 ==> result == nil
ensures result == nil ==> s != nil && kept(*old(s), *s) && len(s.dt) == 512''',
'func (b *byteReader) advance(':'''requires b != nil && 0 <= b.off && b.off <= len(b.b) && n <= 1<<20 && len(b.b) < 1<<62
ensures b != nil && moved(old(b.off), b.off, n) && len(b.b) == len(old(b).b) && same(old(b).b, b.b)''',
'func (b byteReader) Uint32() ':'''requires 0 <= b.off && b.off <= len(b.b)
ensures 4 <= len(b.b)-b.off ==> word(b.b, b.off, result)''',
'func (b byteReader) Uint32NC() ':'''requires 0 <= b.off && b.off <= len(b.b) && len(b.b)-b.off >= 4
ensures word(b.b, b.off, result)''',
'func (b byteReader) remain() ':'''requires 0 <= b.off && b.off <= len(b.b)
ensures result == len(b.b)-b.off''',
}
LOOPS+=[
('	for i, bit := range bits {','invariant len(dst) == len(bits) && based(old(base), bits, dst, i) && next(old(base), bits, i, base)'),
('		for i := range 16 {','invariant len(tmp) == 36 && plain(tmp, i, 0)'),
('		for i := range 32 {','invariant len(tmp) == 53 && plain(tmp, i, 3)'),
('			for j, lu := range t {','invariant full(ext) && upto(i, ext, j)'),
]
TCONTRACTS={
'func newDecSymbol(':'ensures packed(result, nbits, addBits, newState, baseline)',
'func decSymbolValue(':'''requires len(t) <= 256
ensures result1 == nil ==> int(symb) < len(t) && meant(t, symb, result0)
ensures result1 != nil ==> len(t) <= int(symb)''',
'func (s *fseDecoder) setRLE(':'''requires s != nil && len(s.dt) == 512
ensures s != nil && only(*s, symbol)''',
'func fillBase(':'''requires len(bits) == len(dst) && in31(base, bits)
ensures len(dst) == len(old(dst)) && each(base, bits, dst)''',
}
CONTRACTS|=TCONTRACTS
Z=Package('zstdgo','zstd',None,CUTS,LOOPS,CONTRACTS)
# The cuts leave out what only runs if one of these is true.
for n,v in dict(debug='false',debugEncoder='debug',debugDecoder='debug',debugAsserts='debug || false',debugSequences='false',forcePreDef='false').items():
    if Z.const(n).split('= ',1)[1]!=v: die(f'zstd has another value for {n}, so Go runs code that the cuts leave out')
consts=['tablelogAbsoluteMax','maxMemoryUsage','maxTableLog','maxTablesize','minTablelog','maxSymbolValue','debug','debugAsserts','tableLiteralLengths','tableOffsets','tableMatchLengths',
 'maxLiteralLengthSymbol','maxOffsetLengthSymbol','maxMatchLengthSymbol']
Z.write('fse.go','import (\n\t"errors"\n\t"fmt"\n)\n',Z.line('type tableIndex')+'\n','const (\n'+'\n'.join(map(Z.const,consts))+'\n)\n\nvar '+Z.find(r'^\t(maxTableSymbol = .*)$','maxTableSymbol').group(1)+'\n',
 Z.decl('type fseDecoder struct'),Z.line('type decSymbol')+'\n',Z.fn('func (d decSymbol) addBits('),Z.line('type symbolExt')+'\n',Z.fn('func (s *fseDecoder) readNCount('),Z.fn('func (s *fseDecoder) buildDtable('))
Z.write('bytereader.go',Z.decl('type byteReader struct'),*(Z.fn(x) for x in CONTRACTS if 'byteReader)' in x))
def made(name,ens,n,var):
    """A part of initPredefined that makes a table, as a function."""
    return lean(ens)+f'func {name}() []baseOffset {{\n'+Z.piece(n,f'		symbolTableX[{var}] = tmp')+'	return tmp\n}\n'
Z.write('tables.go','import (\n\t"fmt"\n\t"math"\n)\n','const (\n'+Z.const('maxOffsetBits')+'\n)\n',Z.decl('type baseOffset struct'),*map(Z.fn,TCONTRACTS),
 made('literalLengthRows','ensures means(0, result)','		tmp := make([]baseOffset, 36)\n','tableLiteralLengths'),made('matchLengthRows','ensures means(2, result)','		tmp = make([]baseOffset, 53)\n','tableMatchLengths'),
 made('offsetRows','ensures means(1, result)','		tmp = make([]baseOffset, maxOffsetBits+1)\n','tableOffsets'),
 lean('requires i <= 2 && means(i, t)\nensures full(result) && rows(i, result)')+'func extRows(i tableIndex, t []baseOffset) symbolExt {\n	var ext symbolExt\n'+Z.piece('			for j, lu := range t {\n','		}\n\n		// Fill predefined')+'	return ext\n}\n',
 lean('requires i <= 2 && ext != nil && full(*ext) && rows(i, *ext)\nensures result1 == nil && result0 != nil && good(i, *result0) && standard(i, *result0) && equal(*old(ext), *ext)')+'func predefined(i tableIndex, ext *symbolExt) (*fseDecoder, error) {\n	f := new(fseDecoder)\n'+
 Z.piece('			switch tableIndex(i) {\n','			if err := f.buildDtable(')+'	err := f.buildDtable(ext)\n	return f, err\n}\n')
Z.done()

# huff0's Decompress1X, for amd64 and arm64, and its bit reader.
MEM='a reader keeps the memory of the input: go2lean checks that nothing writes to a field with //lean:reads, or to its memory by another name'
CAP='go2lean has no capacity: room is that of dst, and the output is new memory of that size'
ASM="go2lean has no address of an element: the loops in assembly get the slices that Decompress1X sets the context's pointers from"
HCUTS=[
('	bufs           *sync.Pool\n','','the pool of a Decoder, which Decompress1X does not use, is left out'),
('le.Load32(','load32(','the loads of internal/le have their contracts in contracts.go'),
('le.Load64(','load64(','the loads of internal/le have their contracts in contracts.go'),
('	in       []byte\n','	in       []byte //lean:reads\n',MEM),
('Decompress1X(dst, src []byte)','Decompress1X(room int, src []byte)',CAP),
('	if err != nil {\n		return dst, err\n	}\n	maxDecodedSize := cap(dst)\n	dst = dst[:maxDecodedSize]\n','	if err != nil {\n		return nil, err\n	}\n	maxDecodedSize := room\n	dst := make([]byte, maxDecodedSize)\n',CAP),
('''		br.prepareForAsm()
		ctx := decompress1xContext{
			pbr:      &br,
			out:      &dst[0],
			outCap:   maxDecodedSize,
			peekBits: uint8((64 - d.actualTableLog) & 63), // see: bitReaderShifted.peekBitsFast()
			tbl:      &d.dt.single[0],
			ilowest:  &src[0],
			ip:       &br.in[br.off],
		}
		if d.actualTableLog <= 4 {
			decompress1x_4b_main_loop_asm(&ctx)
		} else if d.actualTableLog <= 8 {
			decompress1x_8b_main_loop_asm(&ctx)
		} else {
			decompress1x_main_loop_asm(&ctx)
		}
		decoded = ctx.decoded
''','''		br.prepareForAsm()
		if d.actualTableLog <= 4 {
			decoded = d.decompress1x_4b_main_loop_asm(&br, dst)
		} else if d.actualTableLog <= 8 {
			decoded = d.decompress1x_8b_main_loop_asm(&br, dst)
		} else {
			decoded = d.decompress1x_main_loop_asm(&br, dst)
		}
''',ASM),
('			br.close()\n			return nil, ErrMaxDecodedSizeExceeded\n','			return nil, ErrMaxDecodedSizeExceeded\n','go2lean wants the invariant of a loop at a return too: the last call of close in the loop, whose result is not used, is left out'),
('	return dst, br.close()\n','	err = br.close()\n	return dst, err\n','go2lean wants a call that writes in a statement of its own: the last return is two statements'),
]
ARR='go2lean has the address of an element for a slice, and not for an array: the four readers are in a slice'
NAME='go2lean has one name for a place: the last loop says br[i] for its br'
OUT='go2lean has no two names for the same memory: Decompress4X writes to dst, and base is where the rest of it starts, which huff0 calls out'
CAP4='go2lean has no capacity: the length of the dst of Decompress4X is its capacity'
HCUTS+=[
('	if cap(dst) < fallback8BitSize && use8BitTables {\n','	if len(dst) < fallback8BitSize && use8BitTables {\n',CAP4),
('	var br [4]bitReaderShifted\n','	br := make([]bitReaderShifted, 4)\n',ARR),
('	dstSize := cap(dst)\n	dst = dst[:dstSize]\n	out := dst\n','	dstSize := len(dst)\n	base := 0\n',OUT),
('''		for i := range br {
			br[i].prepareForAsm()
		}
		ctx := decompress4xContext{
			pbr:      &br,
			peekBits: uint8((64 - d.actualTableLog) & 63), // see: bitReaderShifted.peekBitsFast()
			out:      &out[0],
			dstEvery: dstEvery,
			tbl:      &single[0],
			limit:    &out[limit],
			// The 6-byte jump table sits below stream 0 inside src, so the
			// lowest window may reach into it; restoreFromAsm accounts for
			// bytes below a stream's start. Bounding by src rather than by
			// stream 0 keeps the asm running about six bytes longer, which
			// matters for streams with very short codes.
			ilowest: &src[0],
		}
		for i := range br {
			ctx.ip[i] = &br[i].in[br[i].off]
		}
		switch nSyms {
		case fast4bSymbols:
			decompress4x_4b_main_loop_asm(&ctx)
		case fast8bSymbols:
			decompress4x_8b_main_loop_asm(&ctx)
		default:
			decompress4x_main_loop_asm(&ctx)
		}

		decoded = ctx.decoded
		out = out[decoded/4:]
''','''		for i := range br {
			br[i].prepareForAsm()
		}
		switch nSyms {
		case fast4bSymbols:
			decoded = d.decompress4x_4b_main_loop_asm(br, dst, dstEvery, limit, src)
		case fast8bSymbols:
			decoded = d.decompress4x_8b_main_loop_asm(br, dst, dstEvery, limit, src)
		default:
			decoded = d.decompress4x_main_loop_asm(br, dst, dstEvery, limit, src)
		}

		base = decoded / 4
''',ASM+'. '+OUT),
('min(offset+remainBytes, len(out))','min(offset+remainBytes, len(dst)-base)',OUT),
('	for i := range br {\n		offset := dstEvery * i','	for i := range 4 {\n		offset := dstEvery * i',ARR),
('		br := &br[i]\n		bitsLeft := br.rem','		bitsLeft := br[i].rem',NAME),
('			br.fill()\n			if offset','			br[i].fill()\n			if offset',NAME),
('			val := br.peek','			val := br[i].peek',NAME),
('			nBits := uint8(v)\n			br.adv','			nBits := uint8(v)\n			br[i].adv',NAME),
('		err = br.close()\n		if err','		err = br[i].close()\n		if err',NAME),
('			out[offset] = ','			dst[base+offset] = ',OUT),
('	return dst, nil\n','	return slices.Clone(dst), nil\n',OUT),
]
HLOOPS=[
('	for b.off > 0 {','''invariant b != nil && filling(*old(b), *b)
decreases b.off'''),
('	for bitsLeft > 0 {','''invariant d != nil && going(*d, src, br, dst, bitsLeft, maxDecodedSize)
decreases maxDecodedSize - len(dst)'''),
('	for i := range 3 {','''invariant split4(src, br, i, start)'''),
('		for i := range br {\n			br[i].prepareForAsm()','''invariant prepared4(src, br, i)'''),
('		for i := range br {\n			if err := br[i].restoreFromAsm(); err != nil {','''invariant len(dst) == dstSize && d != nil && mid4(*d, src, br, dst, dstEvery, base, decoded, i)'''),
('	for i := range 4 {\n		offset := dstEvery * i','''invariant len(dst) == dstSize && d != nil && outer4(*d, src, br, dst, dstEvery, base, remainBytes, decoded, i)'''),
('		for bitsLeft > 0 {','''invariant len(dst) == dstSize && d != nil && inner4(*d, src, br, dst, dstEvery, base, i, offset, bitsLeft)
decreases len(dst) - offset'''),
]
B='func (b *bitReaderShifted) '
HCONTRACTS={
'func highBit32(':'''requires val != 0
ensures log2(val, n)''',
B+'init(':'''requires b != nil && len(in) < 1<<45
ensures result == nil ==> b != nil && within(*b, in) && started(*b, in) && !bad(in)
ensures result != nil ==> bad(in)''',
B+'peekBitsFast(':'''requires b != nil
ensures peeked(b.value, n, result)''',
B+'advance(':'''requires b != nil
ensures b != nil && advanced(*old(b), *b, n)''',
B+'fillFastStart(':'''requires b != nil && within(*b, b.in) && 8 <= b.off && b.bitsRead == 64
ensures b != nil && within(*b, old(b).in) && b.off == old(b).off-8 && b.bitsRead == 0''',
B+'fill(':'''requires b != nil && (within(*b, b.in) || b.off == 0)
ensures b != nil && eq(b.in, old(b).in)
ensures b.off == 0 || b.bitsRead <= 32
ensures old(b).off == 0 ==> eqr(*b, *old(b))
ensures within(*old(b), old(b).in) ==> within(*b, b.in) && same(*old(b), *b)''',
B+'remaining(':'''requires b != nil
ensures left(*b, result)''',
B+'canUseAsm(':'''requires b != nil
ensures result == (b.off >= 8)''',
B+'prepareForAsm(':'''requires b != nil && within(*b, b.in) && 8 <= b.off && b.bitsRead <= 8 && inside(b.off, 8, b.in)
ensures b != nil && eq(b.in, old(b).in) && full(*b, b.in) && same(*old(b), *b)''',
B+'close(':'''requires b != nil
ensures done(*old(b)) ==> result == nil
ensures result == nil ==> done(*old(b))''',
}
HCONTRACTS[B+'restoreFromAsm(']='''requires b != nil && (b.off < 1<<60 || b.off >= 1<<63)
ensures b != nil && eq(b.in, old(b).in)
ensures result == nil ==> back(*old(b), *b)
ensures result != nil ==> gone(*old(b))'''
DEC='func (d *Decoder) Decompress1X('; DEC4='func (d *Decoder) Decompress4X('
HCONTRACTS[DEC4]='''requires d != nil && valid(*d) && codes(*d) && len(dst) < 1<<45 && len(src) < 1<<45
ensures result1 == nil && (len(old(dst)) >= fallback8BitSize || d.actualTableLog > 8) ==> len(result0) == len(old(dst)) && decodes4(*d, src, result0)
ensures result1 != nil && (len(old(dst)) >= fallback8BitSize || d.actualTableLog > 8) ==> nothing4(*d, src, old(dst))
ensures eq(src, old(src)) && equal(*old(d), *d)'''
HCONTRACTS[DEC]='''requires d != nil && valid(*d) && 0 <= room && room < 1<<45 && len(src) < 1<<45
ensures result1 == nil ==> len(result0) <= room && decodes(*d, src, result0)
ensures result1 != nil ==> bad(src) || nothing(*d, src, room)
ensures eq(src, old(src)) && equal(*old(d), *d)'''
READ='func ReadTable('
S1='go2lean has one way to say which struct a result is: ReadTable writes to s, and does not return it too'
S2='go2lean has no two names for the same memory: after, before and weights give copies of parts of a slice'
S3='ReadTable gets a new Scratch here. TCB/Call/Dict.lean says what prepare chooses for it'
S7='go2lean has no two names for the same memory: cTable is s.prevTable, longer. The loop fills a copy, and then s.prevTable gets it'
S4='the call of fse.Decompress is fseWeights, whose contract huffgo/weights.lean proves from the one of fse.Decompress'
S5='the loops over the weights are a function of their own, histogram'
S6='the loops that write an entry are a function of their own, fill'
RANK='go2lean has no address of an element: ReadTable says rankStats[w] for its *rank'
HCUTS+=[
('''	// collect weight stats. Weights repeat, so four histograms keep each
	// increment from waiting on the previous store to the same counter.
	var hist [4][16]uint32
	var seen uint8
	w := s.huffWeight[:s.symbolLen]
	for ; len(w) >= 4; w = w[4:] {
		hist[0][w[0]&15]++
		hist[1][w[1]&15]++
		hist[2][w[2]&15]++
		hist[3][w[3]&15]++
		seen |= w[0] | w[1] | w[2] | w[3]
	}
	for _, v := range w {
		hist[0][v&15]++
		seen |= v
	}
	var rankStats [16]uint32
	weightTotal := uint32(0)
	for i := range rankStats {
		rankStats[i] = hist[0][i] + hist[1][i] + hist[2][i] + hist[3][i]
	}
	for i := 1; i < len(rankStats); i++ {
		weightTotal += rankStats[i] << (i - 1)
	}
''','	rankStats, weightTotal, seen := histogram(weights(s.huffWeight, s.symbolLen))\n',S5),
('''		// length is a power of two; runs of 4 or more are filled 4 at a time.
		single := s.dt.single[*rank : *rank+length]
		if length >= 4 {
			for i := 0; i < len(single); i += 4 {
				s4 := single[i : i+4 : i+4]
				s4[0], s4[1], s4[2], s4[3] = d, d, d, d
			}
		} else {
			for i := range single {
				single[i] = d
			}
		}
		*rank += length
''','		fill(s.dt.single[rankStats[w]:rankStats[w]+length], d)\n		rankStats[w] += length\n',S6),
('		rank := &rankStats[w]\n','',RANK),('uint16(*rank >> (w - 1))','uint16(rankStats[w] >> (w - 1))',RANK),
('ReadTable(in []byte, s *Scratch) (s2 *Scratch, remain []byte, err error)','ReadTable(in []byte, s *Scratch) (remain []byte, err error)',S1),
('	s, err = s.prepare(nil)\n	if err != nil {\n		return s, nil, err\n	}\n	if len(in) <= 1 {\n','	if len(in) <= 1 {\n',S3),
('return s, nil, ','return nil, ',S1),
('	in = in[1:]\n','	in = after(in, 1)\n',S2),('		in = in[iSize:]\n','		in = after(in, int(iSize))\n',S2),
('''		// FSE compressed weights
		s.fse.DecompressLimit = 255
		hw := s.huffWeight[:]
		s.fse.Out = hw
		b, err := fse.Decompress(in[:iSize], s.fse)
		s.fse.Out = nil
''','		b, err := s.fseWeights(before(in, int(iSize)))\n',S4),
('		if len(b) > 255 {\n','		if b > 255 {\n',S4),('uint16(len(b))','uint16(b)',S4),
('// If no Scratch is provided a new one is allocated.\n// The returned Scratch can be used for encoding or decoding input using this table.\n','',S1),
('''	cTable := s.prevTable
	if cap(cTable) < maxSymbolValue+1 {
		cTable = make([]cTableEntry, 0, maxSymbolValue+1)
	}
	cTable = cTable[:maxSymbolValue+1]
	s.prevTable = cTable[:s.symbolLen]
	s.prevTableLog = s.actualTableLog
	s.canRestore = false

''','	cTable := room(s.prevTable)\n	s.prevTableLog = s.actualTableLog\n	s.canRestore = false\n\n	ws := weights(s.huffWeight, s.symbolLen)\n',S7),
('return s, in, nil','	s.prevTable = keys(cTable, s.symbolLen)\n	return in, nil',S7),
('	for n, w := range s.huffWeight[:s.symbolLen] {\n','	for n, w := range ws {\n',S2),
('	var seen uint8\n	w := s.huffWeight[:s.symbolLen]\n','',S5),('	var rankStats [16]uint32\n	weightTotal := uint32(0)\n','',S5),
('	for _, v := range w {\n		hist[0][v&15]++\n		seen |= v\n','	for i := range w {\n		hist[0][w[i]&15]++\n		seen |= w[i]\n','the invariant needs a name for the number of the round: for _, v := range w has none'),
('rankStats[i] << (i - 1)','rankStats[i] << uint(i-1)','go2lean wants an unsigned number for a shift'),
('		if length >= 4 {\n','		if len(single) >= 4 {\n',S6),
('				s4 := single[i : i+4 : i+4]\n				s4[0], s4[1], s4[2], s4[3] = d, d, d, d\n','				single[i], single[i+1], single[i+2], single[i+3] = d, d, d, d\n','go2lean has no two names for the same memory: s4 is written out'),
]
HLOOPS+=[
('	for ; len(w) >= 4; w = w[4:] {','''invariant tallied(old(w), hist, seen, w)
decreases len(w)'''),
('	for i := range w {','invariant tallies(old(w), hist, seen, w, i)'),
('	for i := range rankStats {','invariant added(hist, rankStats, i)'),
('	for i := 1; i < len(rankStats); i++ {','''invariant 1 <= i && i <= 16 && totalled(rankStats, i, weightTotal)
decreases 16 - i'''),
('			for i := 0; i < len(single); i += 4 {','''invariant 0 <= i && i%4 == 0 && len(single) == len(old(single)) && repeats(single, d, i)
decreases len(single) - i'''),
('			for i := range single {','invariant len(single) == len(old(single)) && repeats(single, d, i)'),
('		for n := uint8(0); n < oSize; n += 2 {','''invariant s != nil && len(s.huffWeight) == 256 && n <= oSize+1 && n%2 == 0 && halves(s.huffWeight, in, n)
decreases int(oSize) + 2 - int(n)'''),
('		for n := uint8(1); n < s.actualTableLog+1; n++ {','''invariant s != nil && 1 <= n && n <= s.actualTableLog+1 && ranked(*s, rankStats, n, nextRankStart)
decreases 300 - int(n)'''),
('	for n, w := range ws {','invariant s != nil && len(s.huffWeight) == 256 && s.symbolLen <= 256 && firsts(s.huffWeight, s.symbolLen, ws) && laid(*s, rankStats, n) && len(cTable) == 256 && keyed(*s, cTable, n) && s.prevTableLog == s.actualTableLog && !s.canRestore && taken(old(in), *s, in)'),
]
HCONTRACTS[READ]='''requires s != nil && len(s.huffWeight) == 256 && len(in) < 1<<48
ensures err == nil ==> s != nil && made(*s) && coded(*s) && taken(in, *s, remain)
ensures err != nil ==> unfit(in)
ensures eq(in, old(in))'''
H=Package('huffgo','huff0',['bitreader.go','huff0.go','compress.go','decompress.go','decompress_asm.go'],HCUTS,HLOOPS,HCONTRACTS)
H.write('bitreader.go','import (\n\t"errors"\n\t"fmt"\n\t"io"\n\t"math/bits"\n)\n',H.decl('type bitReaderShifted struct'),*(H.fn(x) for x in HCONTRACTS if x not in (DEC,DEC4,READ)))
H.write('decompress.go','import (\n\t"errors"\n\t"fmt"\n\t"slices"\n)\n','const (\n'+'\n'.join(map(H.const,['tableLogMax','fallback8BitSize','fastSymbols','fast8bSymbols','fast4bSymbols']))+'\n)\n\nvar '+H.find(r'^\t(ErrMaxDecodedSizeExceeded = .*)$','ErrMaxDecodedSizeExceeded').group(1)+'\n',
 H.decl('type dTable struct'),H.decl('type dEntrySingle struct'),H.decl('type Decoder struct'),H.fn(DEC),H.fn(DEC4))
H.write('table.go','import (\n\t"errors"\n\t"fmt"\n)\n',H.find(r'^\tmaxSymbolValue = \d+$','maxSymbolValue').group(0).replace('\t','const ')+'\n',
'// Scratch has the fields of huff0\'s that ReadTable makes.\ntype Scratch struct {\n'+H.fields('Scratch',['symbolLen','actualTableLog','dt','huffWeight','prevTable','prevTableLog','canRestore'])+'\n}\n',H.decl('type cTableEntry struct'),H.decl('type cTable '),
'''// histogram is what ReadTable does with the weights: how often each comes, 16 and more counted as their low bits, how many entries they fill, and
// all bits that they have.
//
'''+lean('requires len(w) <= 255\nensures counted(w, rankStats, weightTotal, seen)')+'func histogram(w []byte) (rankStats [16]uint32, weightTotal uint32, seen uint8) {\n'+H.piece('	var hist [4][16]uint32\n','	if seen > 15')+'	return\n}\n',
'// fill is how ReadTable writes the entry d to all of single.\n//\n'+lean('requires fours(single)\nensures len(single) == len(old(single)) && all(single, d)')+'func fill(single []dEntrySingle, d dEntrySingle) {\n'+H.piece('		if length >= 4 {\n','		*rank += length\n')+'}\n',
H.fn(READ))
H.done()

# zstd's decode and executeSimple, for amd64 and arm64.
CTX='go2lean has no two names for the same memory: the assembly gets what the context has, and returns what it leaves there, instead of the context'
DBG='the debug output is left out'
CAPS='go2lean has no capacity: outCap and litCap are those of out and literals. After an append outCap is the least that it can be'
DCUTS=[
('	outputLimit  int // Remaining DecodeAll capacity, independent of the frame-size bound.\n','	outputLimit  int // Remaining DecodeAll capacity, independent of the frame-size bound.\n\n	outCap, litCap int\n',CAPS),
('	br := s.br\n\n','','go2lean has no two names for the same memory: decode says s.br for its br'),
('''	ctx := decodeAsmContext{
		llTable:   s.litLengths.fse.dt[:maxTablesize],
		mlTable:   s.matchLengths.fse.dt[:maxTablesize],
		ofTable:   s.offsets.fse.dt[:maxTablesize],
		llState:   uint64(s.litLengths.state.state),
		mlState:   uint64(s.matchLengths.state.state),
		ofState:   uint64(s.offsets.state.state),
		seqs:      seqs,
		iteration: len(seqs) - 1,
		litRemain: len(s.literals),
	}

	if debugDecoder {
		println("decode: decoding", len(seqs), "sequences", br.remain(), "bits remain on stream")
	}

	s.seqSize = 0
	lte56bits := s.maxBits+s.offsets.fse.actualTableLog+s.matchLengths.fse.actualTableLog+s.litLengths.fse.actualTableLog <= 56
	errCode := decodeAsm(s, br, &ctx, lte56bits)
''','''	s.seqSize = 0
	lte56bits := s.maxBits+s.offsets.fse.actualTableLog+s.matchLengths.fse.actualTableLog+s.litLengths.fse.actualTableLog <= 56
	errCode, iteration, litRemain := s.decodeAsm(seqs, lte56bits)
''',CTX+'. The debug output is left out'),
('len(seqs) - ctx.iteration - 1','len(seqs) - iteration - 1',CTX),
('ctx.seqs[i]','seqs[i]',CTX),
('ctx.litRemain','litRemain',CTX),
('	if debugDecoder {\n		println("decode: ", br.remain(), "bits remain on stream. code:", errCode)\n	}\n	err := br.close()\n	if err != nil {\n		printf("Closing sequences: %v, %+v\\n", err, *br)\n	}\n	return err\n','	return s.br.close()\n',DBG),
('len(s.out)+s.seqSize > cap(s.out)','len(s.out)+s.seqSize > s.outCap',CAPS),
('		s.out = s.out[:len(s.out)-addBytes]\n','		s.out = s.out[:len(s.out)-addBytes]\n		s.outCap = len(s.out) + addBytes\n',CAPS),
('	if debugDecoder {\n		printf("Execute %d seqs with literals: %d into %d bytes\\n", len(seqs), len(s.literals), s.seqSize)\n	}\n\n','',DBG),
('out := s.out[:t+s.seqSize]','out := extend(s.out, t+s.seqSize, s.outCap)','go2lean has no capacity: extend, which gets the longer slice, puts it in new memory'),
('cap(s.literals) < len','s.litCap < len',CAPS),
('''	ctx := executeAsmContext{
		seqs:        seqs,
		seqIndex:    0,
		out:         out,
		history:     hist,
		outPosition: t,
		litPosition: 0,
		literals:    s.literals,
		windowSize:  windowSize,
		prefetch:    s.useTwoPass(),
	}
	// useSafe avoids writing past either buffer when the literals or the
	// output lack the extended copies' over-allocation slack.
	useSafe := s.litCap < len(s.literals)+compressedBlockOverAlloc ||
		cap(out) < len(out)+compressedBlockOverAlloc

	ok := executeSimpleAsm(&ctx, useSafe)
''','''	// useSafe avoids writing past either buffer when the literals or the
	// output lack the extended copies' over-allocation slack.
	useSafe := s.litCap < len(s.literals)+compressedBlockOverAlloc ||
		s.outCap < len(out)+compressedBlockOverAlloc

	ok, seqIndex, outPosition, litPosition := executeSimpleAsm(seqs, out, hist, s.literals, t, windowSize, s.outCap, s.litCap, useSafe)
''',CTX+'. '+CAPS),
('seqs[ctx.seqIndex].mo, ctx.outPosition+','seqs[seqIndex].mo, outPosition+',CTX),
('s.literals[ctx.litPosition:]','s.literals[litPosition:]',CTX),
('	t = ctx.outPosition\n','	t = outPosition\n',CTX),
('	if debugDecoder {\n		t += len(s.literals)\n		if t != len(out) {\n			panic(fmt.Errorf("length mismatch, want %d, got %d, ss: %d", len(out), t, s.seqSize))\n		}\n	}\n','',DBG),
]
DCUTS+=[
('return min(cap(s.out),','return min(s.outCap,',CAPS),('return cap(s.out)','return s.outCap',CAPS),('cap(s.out)-len(s.out) <','s.outCap-len(s.out) <',CAPS),
('''	ctx := decodeSyncAsmContext{
		llTable:     s.litLengths.fse.dt[:maxTablesize],
		mlTable:     s.matchLengths.fse.dt[:maxTablesize],
		ofTable:     s.offsets.fse.dt[:maxTablesize],
		llState:     uint64(s.litLengths.state.state),
		mlState:     uint64(s.matchLengths.state.state),
		ofState:     uint64(s.offsets.state.state),
		iteration:   s.nSeqs - 1,
		litRemain:   len(s.literals),
		out:         s.out[:len(s.out):outCap],
		outPosition: len(s.out),
		literals:    s.literals,
		windowSize:  windowSize,
		history:     hist,
	}

	s.seqSize = 0
	startSize := len(s.out)

	lte56bits := s.maxBits+s.offsets.fse.actualTableLog+s.matchLengths.fse.actualTableLog+s.litLengths.fse.actualTableLog <= 56
	errCode := decodeSyncAsm(s, br, &ctx, useSafe, lte56bits)
''','''	s.seqSize = 0
	startSize := len(s.out)

	lte56bits := s.maxBits+s.offsets.fse.actualTableLog+s.matchLengths.fse.actualTableLog+s.litLengths.fse.actualTableLog <= 56
	out := extend(s.out, outCap, outCap)
	errCode, outPosition, litPosition, litRemain, ll, ml, mo := s.decodeSyncAsm(hist, out, windowSize, useSafe, lte56bits)
''',CTX),
('ctx.ll','ll',CTX),('ctx.ml','ml',CTX),('ctx.mo','mo',CTX),('ctx.outPosition','outPosition',CTX),
('		if debugDecoder {\n			println("msl:", s.maxSyncLen, "cap", cap(s.out), "bef:", startSize, "sz:", size-startSize, "mbs:", maxBlockSize, "outsz:", cap(s.out)-startSize)\n		}\n','',DBG),
('	err := br.close()\n	if err != nil {\n		printf("Closing sequences: %v, %+v\\n", err, *br)\n','	err := s.br.close()\n	if err != nil {\n',DBG),
('	s.out = s.out[:t]\n','	s.out = slices.Clone(out[:t])\n','go2lean has no capacity: the assembly gets new memory for the output with all of its room, where zstd reslices s.out'),
('	if debugDecoder {\n		t += len(s.literals)\n		if t != len(s.out) {\n			panic(fmt.Errorf("length mismatch, want %d, got %d", len(s.out), t))\n		}\n	}\n','',DBG),
]
SEQ='func (s *sequenceDecs) decode('; EXE='func (s *sequenceDecs) executeSimple('; SYNC='func (s *sequenceDecs) decodeSyncSimple('
DCONTRACTS={
'func (b *bitReader) finished(':None,'func (b *bitReader) remain(':None,
'func (b *bitReader) close(':'''requires b != nil
ensures b != nil && (result == nil ==> old(b).bitsRead == 64) && (result != nil ==> old(b).bitsRead != 64)''',
SEQ:'''requires s != nil && s.br != nil && s.litLengths.fse != nil && s.matchLengths.fse != nil && s.offsets.fse != nil && good(*s)
requires 1 <= len(seqs) && len(seqs) < 1<<40 && len(s.literals) < 1<<40 && 0 <= s.windowSize && len(s.br.in) < 1<<45
ensures s != nil
ensures result == nil ==> len(seqs) == len(old(seqs)) && done(*old(s), *s, seqs)
ensures result != nil ==> refused(*old(s), old(seqs))''',
EXE:'''requires s != nil && 0 <= s.seqSize && s.seqSize < 1<<40 && len(hist) < 1<<45 && len(s.literals) < 1<<40 && len(seqs) < 1<<40 && 0 <= windowSize
requires len(s.out) <= s.outCap && len(s.literals) <= s.litCap && s.litCap < 1<<45 && s.outCap < 1<<45
requires able(seqs, s.literals) && sized(seqs, s.literals, s.seqSize)
ensures s != nil && kept(*old(s), *s)
ensures result == nil ==> whole(seqs, old(s).out, hist, old(s).literals, s.out, s.literals, windowSize)
ensures result != nil ==> nothing(seqs, old(s).out, hist, old(s).literals, windowSize)''',
}
CAPOK='s != nil && len(s.out) <= s.outCap && s.outCap < 1<<45 && len(s.literals) <= s.litCap && s.litCap < 1<<45 && 0 <= s.outputLimit && s.outputLimit < 1<<61'
SCONTRACTS={
'func (s *sequenceDecs) canUseDictAsHist(':'''requires s != nil && 0 <= s.windowSize && 0 <= blockBound
ensures result ==> len(hist) == 0 && len(s.dict) <= math.MaxInt-s.windowSize''',
'func (s *sequenceDecs) syncOutCap(':f'''requires {CAPOK}
ensures room(*s, result)''',
'func (s *sequenceDecs) useSafeDecodeSync(':f'''requires {CAPOK} && 0 <= s.windowSize && s.maxSyncLen < 1<<63
ensures !result ==> spare(*s)''',
SYNC:f'''requires {CAPOK} && 0 <= s.windowSize && s.maxSyncLen < 1<<63
requires s.br != nil && s.litLengths.fse != nil && s.matchLengths.fse != nil && s.offsets.fse != nil && good(*s)
requires 1 <= s.nSeqs && s.nSeqs < 1<<40 && len(s.literals) < 1<<40 && len(hist) < 1<<45 && len(s.dict) < 1<<45 && len(s.br.in) < 1<<45
ensures s != nil
ensures !result0 ==> result1 == nil && same(*old(s), *s)
ensures result0 && result1 == nil ==> written(*old(s), hist, *s)
ensures result1 != nil ==> rejected(*old(s), hist)''',
}
DCONTRACTS|=SCONTRACTS
COPY='go2lean has no two names for the same memory: the reader and the decoders get copies of what nobody writes to'
MSG='the text of an error that initialize wraps is left out'
DCUTS+=[
('le.Load32(','load32(','the loads of internal/le have their contracts in contracts.go'),('le.Load64(','load64(','the loads of internal/le have their contracts in contracts.go'),
('	in       []byte\n','	in       []byte //lean:reads\n',MEM),('	literals     []byte\n','	literals     []byte //lean:reads\n',MEM),('	s.dt = dt\n','	s.dt = slices.Clone(dt)\n',COPY),
('	s.state = dt[br.getBits(tableLog)]\n','	i := br.getBits(tableLog)\n	s.state = dt[i]\n','go2lean wants a call that writes in a statement of its own'),
('s.fse.dt[:1<<s.fse.actualTableLog]','table(s.fse, 1<<s.fse.actualTableLog)',COPY),
(', out []byte) error {\n',', out []byte, outCap int) error {\n',CAPS),
('	s.br = br\n','	s.br = clone(br)\n',COPY),('	s.windowSize = hist.windowSize\n	s.out = out\n','	s.windowSize = hist.windowSize\n	s.out, s.outCap = slices.Clone(out), outCap\n',CAPS),
('"litLengths:" + err.Error()','"litLengths:"',MSG),('"offsets:" + err.Error()','"offsets:"',MSG),('"matchLengths:" + err.Error()','"matchLengths:"',MSG),
]
BR='func (b *bitReader) '
ICONTRACTS={
'func highBits(':'''requires val != 0 && val < 256
ensures log2(val, n)''',
BR+'get32BitsFast(':'''requires b != nil && 1 <= n && n <= 32
ensures b != nil && shifted(*old(b), *b, n, result)''',
BR+'getBits(':'''requires b != nil && n <= 32 && reads(*b)
ensures b != nil && got(*old(b), *b, n, result)''',
BR+'fillFastStart(':'''requires b != nil && 8 <= b.cursor && b.cursor <= len(b.in)
ensures b != nil && first64(*old(b), *b)''',
BR+'fill(':'''requires b != nil && reads(*b) && 0 <= b.cursor && b.cursor <= len(b.in)
ensures b != nil && 0 <= b.cursor && b.cursor <= len(b.in) && filled(*old(b), *b)''',
BR+'init(':'''requires b != nil && len(in) < 1<<48
ensures result == nil ==> b != nil && begins(*b, in)
ensures result != nil ==> empty(in)''',
'func (s *fseState) init(':'''requires s != nil && br != nil && reads(*br) && br.bitsRead <= 100 && words(dt, tableLog)
ensures s != nil && br != nil && began(*old(br), *br, tableLog, dt, s.state)''',
'func (s *sequenceDec) init(':'''requires s != nil && br != nil && reads(*br) && br.bitsRead <= 100 && (s.fse != nil ==> holds(*s.fse))
ensures result == nil ==> s != nil && br != nil && s.fse != nil && begun(*old(s), *s, *old(br), *br)
ensures result != nil ==> old(s).fse == nil''',
'func (s *sequenceDecs) initialize(':'''requires s != nil && br != nil && hist != nil && reads(*br) && br.bitsRead <= 64 && far(*br) && offsets(hist.recentOffsets)
requires (s.litLengths.fse != nil ==> goodLL(*s.litLengths.fse)) && (s.offsets.fse != nil ==> goodOF(*s.offsets.fse)) && (s.matchLengths.fse != nil ==> goodML(*s.matchLengths.fse))
ensures result == nil ==> s != nil && s.br != nil && s.litLengths.fse != nil && s.matchLengths.fse != nil && s.offsets.fse != nil && good(*s)
ensures result == nil ==> hist != nil && started(*old(br), *old(s), *s, hist.recentOffsets, hist.windowSize, out, outCap)
ensures result != nil ==> old(s).litLengths.fse == nil || old(s).offsets.fse == nil || old(s).matchLengths.fse == nil''',
}
DLOOPS=[('	for b.cursor > 0 {','''invariant b != nil && 0 <= b.cursor && b.cursor <= len(b.in) && filling(*old(b), *b)
decreases b.cursor''')]
DCONTRACTS|=ICONTRACTS
D=Package('decgo','zstd',['seqdec_asm.go','seqdec.go','bitreader.go','fse_decoder.go','blockdec.go','zstd.go','history.go'],DCUTS,DLOOPS,{k:v for k,v in DCONTRACTS.items() if v})
D.write('decode.go','import (\n\t"fmt"\n\t"io"\n)\n','const (\n'+'\n'.join(map(D.const,['tablelogAbsoluteMax','maxMemoryUsage','maxTableLog','maxTablesize','maxSymbolValue','maxCompressedBlockSize',
 'errorMatchLenOfsMismatch','errorMatchLenTooBig','errorNotEnoughLiterals','errorOverread']))+'\n)\n',
 D.line('type decSymbol')+'\n',*(D.decl(f'type {t} struct') for t in ('fseState','fseDecoder','sequenceDec','seqVals','bitReader','sequenceDecs')),*(D.fn(x) for x in DCONTRACTS if x!=EXE and x not in SCONTRACTS and x not in ICONTRACTS))
D.write('execute.go','import "fmt"\n','const (\n'+D.const('compressedBlockOverAlloc')+'\n)\n',D.fn(EXE))
D.write('sync.go','import (\n\t"errors"\n\t"fmt"\n\t"io"\n\t"math"\n\t"slices"\n)\n','const (\n'+'\n'.join(map(D.const,['noError','errorMatchOffTooBig','errorNotEnoughSpace']))+'\n)\n\nvar '+D.find(r'^\t(ErrDecoderSizeExceeded = .*)$','ErrDecoderSizeExceeded').group(1)+'\n',*map(D.fn,SCONTRACTS))
D.write('start.go','import (\n\t"errors"\n\t"math/bits"\n\t"slices"\n)\n','// history has the fields of zstd\'s that initialize reads.\ntype history struct {\n'+D.fields('history',['recentOffsets','windowSize'])+'\n}\n',*map(D.fn,ICONTRACTS))
D.done()

# The loop of encode that writes the sequences, for amd64 and arm64, and buildCTable.
TT,TA='ofTT, mlTT, llTT []symbolTransform, ofTab, mlTab, llTab []uint16','ofTT, mlTT, llTT, ofTab, mlTab, llTab'
ECUTS=[
('			buf = slices.Grow(buf[:w.pos], (seq+1)*seqMaxBytes+16)\n			buf = buf[:cap(buf)]\n','			buf = grow(buf[:w.pos], (seq+1)*seqMaxBytes+16)\n','go2lean has no capacity: grow has the least that Go guarantees, and puts the longer slice in new memory'),
('		if seqEncAsmEnabled && !debugSequences {\n			w, ofState','		w, ofState','only the call of the assembly is left, without the loop in Go that the debug output needs'),
('		} else {\n			w, ofState, mlState, llState = encodeSeqsGo(seqs, seq, stop, buf, w, '+TA+', ofState, mlState, llState)\n		}\n','','only the call of the assembly is left, without the loop in Go that the debug output needs'),
]
FIT=f'fits(seqs, -1, seq, {TA}, ofState, mlState, llState)'
ELOOPS=[
('	for seq >= 0 {',f'''invariant -1 <= seq && seq <= old(seq) && 0 <= w.pos && w.pos <= len(buf) && len(buf) < 1<<46 && w.nb <= 37 && few(w)
invariant len(buf) < 1<<45 || seq < 0 || w.pos+12*(seq+1)+16 <= len(buf)
invariant {FIT}
invariant wrote(seqs, seq, old(seq), {TA}, old(ofState), old(mlState), old(llState), wrOut, old(w), ofState, mlState, llState, buf, w)
decreases left(seq, buf, w)'''),
]
NEW='go2lean has no capacity: allocCtable always makes new tables, and what is in them does not matter to the proof'
ALIAS='go2lean has no two names for the same memory: buildCTable says s.ct.tableSymbol, s.ct.stateTable and s.ct.symbolTT for its tableSymbol, table and symbolTT'
HEADS='go2lean has no slice of an array in a function that writes to the array\'s struct: head gives a copy of the first probabilities'
ECUTS+=[
('''	// get tableSymbol that is big enough.
	if cap(s.ct.tableSymbol) < tableSize {
		s.ct.tableSymbol = make([]byte, tableSize)
	}
	s.ct.tableSymbol = s.ct.tableSymbol[:tableSize]

''','	s.ct.tableSymbol = make([]byte, tableSize)\n',NEW),
('''	if cap(s.ct.stateTable) < ctSize {
		s.ct.stateTable = make([]uint16, ctSize)
	}
	s.ct.stateTable = s.ct.stateTable[:ctSize]

	if cap(s.ct.symbolTT) < 256 {
		s.ct.symbolTT = make([]symbolTransform, 256)
	}
	s.ct.symbolTT = s.ct.symbolTT[:256]
''','	s.ct.stateTable = make([]uint16, ctSize)\n	s.ct.symbolTT = make([]symbolTransform, 256)\n',NEW),
('// If existing tables a re big enough, they are simply re-used.\n','',NEW),
('	s.allocCtable()\n	tableSymbol := s.ct.tableSymbol[:tableSize]\n','	s.allocCtable()\n',ALIAS),('	// Build table\n	table := s.ct.stateTable\n','	// Build table\n',ALIAS),
('		total := int16(0)\n		symbolTT := s.ct.symbolTT[:s.symbolLen]\n','		total := int16(0)\n',ALIAS),
('	tableSymbol[highThreshold] =','	s.ct.tableSymbol[highThreshold] =',ALIAS),('	tableSymbol[position] =','	s.ct.tableSymbol[position] =',ALIAS),
('range tableSymbol {','range s.ct.tableSymbol {',ALIAS),('	table[cumul[v]] =','	s.ct.stateTable[cumul[v]] =',ALIAS),('	symbolTT[i].','	s.ct.symbolTT[i].',ALIAS),
('range s.norm[:s.symbolLen-1] {','range head(s.norm, s.symbolLen-1) {',HEADS),('range s.norm[:s.symbolLen] {','range head(s.norm, s.symbolLen) {',HEADS),
('			for range v {\n','			for r := range v {\n				_ = r\n','the invariant needs a name for the number of the round, which Go then has to use'),
]
KEEP='s != nil && same(*old(s), *s) && sized(*s)'
# The loops of buildCTable, zstd's and fse's.
def table(KEEP,gone): return [
('		for ui, v := range head(s.norm, s.symbolLen-1) {',f'invariant {KEEP} && sums(*s, cumul, ui) && lows(*s, ui, highThreshold)'),
('		for ui, v := range head(s.norm, s.symbolLen) {',f'invariant {KEEP} && going(*s, ui, 0, highThreshold, position) && free(*s, ui, 0, position)'),
('			for r := range v {',f'invariant {KEEP} && going(*s, ui, r, highThreshold, position) && free(*s, ui, r, position)'),
('				for position > highThreshold {','''invariant '''+gone+'''(*s, ui, r, highThreshold, position)
decreases rest(*s, position)'''),
('		for u, v := range s.ct.tableSymbol {',f'invariant {KEEP} && spread(*s) && placed(*s, cumul, u)'),
('		for i, v := range head(s.norm, s.symbolLen) {',f'invariant {KEEP} && filed(*s) && entries(*s, i, total)'),
]
# The loops of normalizeCount and normalizeCount2, zstd's and fse's. N is how many values are counted, if the words don't know it from the struct.
HC='for i, cnt := range headCount(s.count, s.symbolLen) {\n'
UN='s != nil && uncounted(*old(s), *s)'
def counts(N,has=UN): return [('	'+HC+'		// already handled',f'invariant {has} && first1(*s, {N}i, stillToDistribute, largest, largestP)'),
('	'+HC+'		if cnt == 0 {\n			s.norm[i] = 0\n			continue\n		}\n		if cnt <= lowThreshold {\n			s.norm[i] = -1\n			distributed++',f'invariant {UN} && rare(*s, {N}i, distributed, total, lowOne)'),
('		'+HC+'			if (s.norm[i] == notYetAssigned) && (cnt <= lowOne) {',f'invariant {UN} && second(*s, {N}i, distributed, total, lowOne)'),
('	'+HC+'		if s.norm[i] == notYetAssigned {',f'invariant {UN} && rest1(*s, i, distributed, total, mid, rStep, tmpTotal)'),
('		for i := uint32(0); toDistribute > 0; i = (i + 1) % (uint32(s.symbolLen)) {',f'invariant {UN} && rounds(*s, i, toDistribute)\ndecreases turns(*s, i, toDistribute)')]
ELOOPS+=table(KEEP+' && aside(*old(s), *s)','gone')+counts('length, ','s != nil && renormed(*old(s), *s, tableLog)')
COUNTS='go2lean has no range over a part of an array: the loop goes over a copy'
ECUTS+=[('for i, cnt := range s.count[:s.symbolLen] {','for i, cnt := range headCount(s.count, s.symbolLen) {',COUNTS),
('''		if debugAsserts {
			err = s.validateNorm()
			if err != nil {
				return err
			}
		}
''','','what Go never runs is left out'),
('''	if debugAsserts {
		err := s.validateNorm()
		if err != nil {
			return err
		}
	}
''','','what Go never runs is left out')]
OUT='go2lean does not assign to a parameter that a function writes to: out begins as a copy'
ECUTS+=[('writeCount(out []byte) ([]byte, error) {\n','writeCount(dst []byte) ([]byte, error) {\n	out := slices.Clone(dst)\n',OUT),('		return append(out, s.rleVal), nil\n','		out = append(out, s.rleVal)\n		return out, nil\n','go2lean wants an append in a statement of its own'),
('''	if cap(out) < outP+maxHeaderSize {
		out = append(out, make([]byte, maxHeaderSize*3)...)
		out = out[:len(out)-maxHeaderSize*3]
	}
	out = out[:outP+maxHeaderSize]
''','	out = grow(out, maxHeaderSize)\n','go2lean has no capacity: grow has the least that Go guarantees, and puts the longer slice in new memory'),
('fmt.Errorf("internal error: %d > %d, maxheader: %d, sl: %d, tl: %d, normcount: %v", outP+2, len(out), maxHeaderSize, s.symbolLen, int(tableLog), s.norm[:s.symbolLen])','errors.New("internal error: too long")','the text of an error')]
def cw(i,p): return f'counting(*s, dst, {i}, remaining, {p}, bitStream, bitCount, out, outP)'
ELOOPS+=[
('	for remaining > 1 {',f'''invariant {cw('charnum','previous0')} && 1 <= bitCount && bitCount <= 16
invariant power(threshold, nbBits) && threshold <= remaining && int(remaining) < 2*int(threshold)
decreases 300 - int(charnum)'''),
('			for s.norm[charnum] == 0 {','''invariant zeros(*s, start, charnum)
decreases 300 - int(charnum)'''),
('			for charnum >= start+24 {',f'''invariant {cw('start','true')} && 1 <= bitCount && bitCount <= 16 && zeros(*s, start, charnum)
decreases 300 - int(start)'''),
('			for charnum >= start+3 {',f'''invariant {cw('start','true')} && owed(start, charnum, bitCount) && zeros(*s, start, charnum)
decreases 300 - int(start)'''),
('		for remaining < threshold {','''invariant power(threshold, nbBits) && 1 <= remaining && int(remaining) < 2*int(threshold)
decreases threshold'''),
]
ECONTRACTS={
'func tableStep(':'''requires tableSize <= 512
ensures steps(tableSize, result)''',
'func highBit(':'''requires true
ensures logOf(val, n)''',
'func (s *fseEncoder) allocCtable(':'''requires s != nil && s.actualTableLog <= 9
ensures s != nil && same(*old(s), *s) && sized(*s) && aside(*old(s), *s)''',
'func (s *fseEncoder) buildCTable(':'''requires s != nil && valid(*s)
ensures result == nil && s != nil && same(*old(s), *s) && sized(*s) && encodes(*s) && aside(*old(s), *s)''',
'func (s *fseEncoder) optimalTableLog(':'''requires s != nil && histogram(*s, length) && 8 <= maxLog && maxLog <= 9
ensures s != nil && relogged(*old(s), *s) && s.actualTableLog <= maxLog && tally(*s, length)''',
'func (s *fseEncoder) normalizeCount2(':'''requires s != nil && tally(*s, length)
ensures result == nil && s != nil && uncounted(*old(s), *s) && shared(*s)''',
'func (s *fseEncoder) normalizeCountMax(':'''requires s != nil && histogram(*s, length) && !s.reUsed && 8 <= maxLog && maxLog <= 9
ensures result == nil && s != nil && normalized(*old(s), *s) && 5 <= s.actualTableLog && s.actualTableLog <= maxLog && s.useRLE == (s.maxCount == length)
ensures !s.useRLE ==> shared(*s) && sized(*s) && encodes(*s)''',
'func (s *fseEncoder) writeCount(':'''requires s != nil && len(dst) < 1<<45 && (!s.useRLE && !s.preDefined && !s.reUsed ==> describable(*s))
ensures result1 == nil && equal(*old(s), *s) && headed(*s, dst, result0)''',
'func (s *fseEncoder) setRLE(':'''requires s != nil && s.actualTableLog <= 9 && len(s.norm) == 256
ensures s != nil && remade(*old(s), *s) && single(*s, val)''',
'func (s *fseEncoder) bitCost(':'''requires s != nil && len(s.ct.symbolTT) == 256
ensures true''',
'func (s *fseEncoder) approxSize(':'''requires s != nil && usable(*s) && 1 <= len(hist) && len(hist) <= 53
ensures result == math.MaxUint32 || result < 1<<24 && covers(*s, hist)''',
'func log2Fix8(':'''requires true
ensures true''',
'func minNewSize(':'''requires len(hist) <= 53
ensures result < 1<<25''',
'func (s *fseEncoder) maxHeaderSize(':'''requires s != nil && s.symbolLen <= 53 && s.actualTableLog <= 9
ensures result <= 512 && (!s.preDefined ==> 8 <= result)''',
'func (b *blockEnc) chooseComp(':'''requires b != nil && cur != nil && prev != nil && preDef != nil && b.seqMargin < 1<<19 && len(hdr) == 0 && 8 <= maxLog && maxLog <= 9
requires histogram(*cur, nSeq) && topped(*cur) && peaked(*cur) && counts(*cur, rle) && !cur.reUsed && !cur.preDefined && cur.actualTableLog <= 9 && usable(*prev) && usable(*preDef)
ensures result3 == nil && result0 != nil && cur != nil && remade(*old(cur), *cur) && cur.actualTableLog <= 9 && result1 <= 3 && equal(*old(prev), *prev) && equal(*old(preDef), *preDef) && b != nil && *b == *old(b)
ensures result1 == compModePredefined ==> equal(*result0, *preDef) && knows(*preDef, *cur)
ensures result1 == compModeRLE ==> equal(*result0, *cur) && single(*cur, rle) && only(*cur, rle) && cur.maxCount == nSeq
ensures result1 == compModeFSE ==> equal(*result0, *cur) && !cur.useRLE && cur.maxCount != nSeq && 5 <= cur.actualTableLog && cur.actualTableLog <= maxLog && shared(*cur) && sized(*cur) && encodes(*cur)
ensures result1 == compModeRepeat ==> equal(*result0, *prev) && knows(*prev, *cur)''',
'func llCode(':'''requires litLength < 1<<17
ensures result <= 35 && namesLL(result, litLength)''',
'func mlCode(':'''requires mlBase < 1<<17
ensures result <= 52 && namesML(result, mlBase)''',
'func ofCode(':'''requires offset != 0 && offset < 1<<31
ensures result <= 30 && namesOF(result, offset)''',
'func histMax(':'''requires 1 <= len(h) && len(h) <= 256
ensures int(maxSym) < len(h) && topmost(h, maxSym, maxCount)''',
'func (s *fseEncoder) HistogramFinished(':'''requires s != nil
ensures s != nil && finished(*old(s), *s, maxSymbol, maxCount)''',
'func (b *blockEnc) genCodes(':'''requires b != nil && 1 <= len(sequences) && len(sequences) <= 65535 && small(sequences)
requires llEnc != nil && ofEnc != nil && mlEnc != nil && fresh(*llEnc) && fresh(*ofEnc) && fresh(*mlEnc)
ensures len(sequences) == len(old(sequences)) && allCoded(old(sequences), sequences) && llEnc != nil && ofEnc != nil && mlEnc != nil && b != nil && *b == *old(b)
ensures recounted(*old(llEnc), *llEnc) && histogramLL(*llEnc, sequences)
ensures recounted(*old(ofEnc), *ofEnc) && histogramOF(*ofEnc, sequences)
ensures recounted(*old(mlEnc), *mlEnc) && histogramML(*mlEnc, sequences)''',
'func (b *bitWriter) addBits16NC(':'''requires b != nil && clean(*b) && bits <= 16 && b.nBits+bits <= 64
ensures b != nil && clean(*b) && added(*old(b), *b, value, bits)''',
'func (b *bitWriter) addBits32NC(':'''requires b != nil && clean(*b) && bits <= 31 && b.nBits+bits <= 64
ensures b != nil && clean(*b) && added32(*old(b), *b, value, bits)''',
'func (b *bitWriter) addBits16Clean(':'''requires b != nil && clean(*b) && bits == 1 && value == 1 && b.nBits <= 63
ensures b != nil && clean(*b) && added(*old(b), *b, value, bits)''',
'func (b *bitWriter) flush32(':'''requires b != nil && clean(*b) && b.nBits <= 63 && len(b.out) < 1<<40
ensures b != nil && clean(*b) && b.nBits <= 31 && moved(*old(b), *b)''',
'func (b *bitWriter) flushAlign(':'''requires b != nil && clean(*b) && len(b.out) < 1<<40
ensures b != nil && all(*old(b), b.out)''',
'func (b *bitWriter) close(':'''requires b != nil && clean(*b) && b.nBits <= 63 && len(b.out) < 1<<40
ensures b != nil && closed(*old(b), b.out)''',
'func (b *bitWriter) reset(':'''requires b != nil
ensures b != nil && b.bitContainer == 0 && b.nBits == 0 && eq(b.out, out)''',
'func (c *cState) init(':'''requires c != nil && ct != nil && lands(ct.stateTable, first)
ensures c != nil && ct != nil && landed(old(ct).stateTable, ct.stateTable, first, c.state) && besides(*old(ct), *ct)''',
'func (c *cState) flush(':'''requires c != nil && bw != nil && clean(*bw) && bw.nBits <= 63 && tableLog <= 9 && len(bw.out) < 1<<39
ensures c != nil && bw != nil && clean(*bw) && bw.nBits <= 40 && flushed(*old(bw), *bw, old(c).state, tableLog)''',
'func (s *fseEncoder) setBits(':'''requires s != nil && len(s.ct.symbolTT) == 256 && 1 <= s.symbolLen && s.symbolLen <= 256 && (len(transform) == 0 || int(s.symbolLen) <= len(transform) && (!s.useRLE || int(s.rleVal) < len(transform)))
ensures s != nil && (old(s).reUsed || old(s).preDefined ==> equal(*old(s), *s)) && (!old(s).reUsed && !old(s).preDefined ==> otherwise(*old(s), *s) && extras(*old(s), *s, old(transform))) && eq(old(transform), transform)''',
'func (h *blockHeader) setLast(':'''requires h != nil
ensures h != nil && lastSet(*old(h), *h, b)''',
'func (h *blockHeader) setSize(':'''requires h != nil && v < 1<<21
ensures h != nil && sizeSet(*old(h), *h, v)''',
'func (h *blockHeader) setType(':'''requires h != nil && t < 4
ensures h != nil && typeSet(*old(h), *h, t)''',
'func (h blockHeader) appendTo(':'''requires len(b) < 1<<45
ensures behind(b, result, h)''',
'func (h *literalsHeader) setType(':'''requires h != nil && t < 4
ensures h != nil && kind(*old(h), *h, t)''',
'func (h *literalsHeader) setSize(':'''requires h != nil && 0 <= regenLen && regenLen < 1<<19
ensures h != nil && rawSized(*old(h), *h, regenLen)''',
'func (h *literalsHeader) setSizes(':'''requires h != nil && 0 <= compLen && compLen < 1<<18 && 0 <= inLen && inLen < 1<<18 && short(compLen, inLen, single)
ensures h != nil && packSized(*old(h), *h, compLen, inLen, single)''',
'func (h literalsHeader) appendTo(':'''requires counted(h) && len(b) < 1<<45
ensures follows(b, result, h)''',
'func (h literalsHeader) size(':'''requires true
ensures long(h, result)''',
}
COUNTED=['func (s *fseEncoder) '+x+'(' for x in ('optimalTableLog','normalizeCountMax','normalizeCount2','writeCount')]
CHOSEN=['func (s *fseEncoder) setRLE(','func (s *fseEncoder) bitCost(','func (s *fseEncoder) approxSize(','func log2Fix8(','func minNewSize(','func (s *fseEncoder) maxHeaderSize(','func (b *blockEnc) chooseComp(']
GENERATED=['func llCode(','func mlCode(','func ofCode(','func histMax(','func (s *fseEncoder) HistogramFinished(','func (b *blockEnc) genCodes(']
WRITES=['func (b *bitWriter) '+x+'(' for x in ('addBits16NC','addBits32NC','addBits16Clean','flush32','flushAlign','close','reset')]+['func (c *cState) init(','func (c *cState) flush(','func (s *fseEncoder) setBits(']
HEADERS=['func (h *blockHeader) '+x+'(' for x in ('setLast','setSize','setType')]+['func (h blockHeader) appendTo(']+['func (h *literalsHeader) '+x+'(' for x in ('setType','setSize','setSizes')]+['func (h literalsHeader) appendTo(','func (h literalsHeader) size(']
RAN='what Go never runs is left out'
for f,x in (('fse_encoder.go',CHOSEN[0]),('fse_encoder.go',CHOSEN[1]),('blockenc.go',CHOSEN[-1]),('blockenc.go',GENERATED[-1]),*(('blockenc.go',x) for x in HEADERS)):
    t=re.search('^'+re.escape(x)+r'(?:.*\n)*?\}$',open(os.path.join(ROOT,'zstd',f)).read(),re.M).group(0)
    ECUTS+=[(m.group(0),'',RAN) for m in re.finditer(r'^(\t+)if debug(?:Encoder|Asserts)(?: && [^|\n]*)? \{\n(?:(?!\1\}).*\n)*\1\}\n',t,re.M)]+[(m.group(0),f'panic("{m.group(1)}")','the text of a panic has no number') for m in re.finditer(r'panic\(fmt\.Errorf\("([^"%]*?)(?: \(%d\))?", \w+\)\)',t)]
ECUTS+=[(' || forcePreDef','',RAN),('hist := cur.count[:cur.symbolLen]\n','hist := headCount(cur.count, cur.symbolLen)\n',COUNTS)]
ELOOPS+=[('	for i, v := range hist {','invariant covers0(*s, hist, i)'),
('	for i, c := range slices.Backward(hist) {','invariant int(nnz)+int(zeros) <= iterations() && iterations() <= len(hist) && int(hdr) <= 4+64*int(nnz)')]
HIST='go2lean has no pointer to a field: what goes through Histogram writes to the counts themselves'
ECUTS+=[('genCodes() {\n','genCodes(sequences []seq, llEnc, ofEnc, mlEnc *fseEncoder) {\n','go2lean writes no struct that holds pointers: what genCodes changes are its parameters'),
('	seqs := b.sequences\n	for i := range seqs {\n		seq := &seqs[i]\n','	for i := range sequences {\n		seq := &sequences[i]\n','go2lean has no two names for the same memory: genCodes says sequences for its seqs')]
for p,m in (('ll','maxLiteralLengthSymbol'),('of','maxOffsetBits'),('ml','maxMatchLengthSymbol')):
    ECUTS+=[(f'	{p}H := b.coders.{p}Enc.Histogram()\n','',HIST),(f'	clear({p}H[:{m}+1])\n',f'	for i := range {m} + 1 {{\n		{p}Enc.count[i] = 0\n	}}\n','go2lean has no clear of a part of an array'),(f'		{p}H[v]++\n',f'		{p}Enc.count[v]++\n',HIST),
     (f'	b.coders.{p}Enc.HistogramFinished(histMax({p}H[:{m}+1]))\n',f'	{p}Sym, {p}Max := histMax(headCount({p}Enc.count, {m}+1))\n	{p}Enc.HistogramFinished({p}Sym, {p}Max)\n','go2lean has no call with the two results of another: they get names')]
    ELOOPS+=[(f'	for i := range {m} + 1 {{',f'invariant {p}Enc != nil && cleared(*old({p}Enc), *{p}Enc, i)')]
ECUTS+=[('b.sequences','sequences','go2lean writes no struct that holds pointers: what genCodes changes are its parameters')]
ELOOPS+=[('	for i, v := range h {','invariant 0 <= ms && ms < len(h) && seen(h, i, ms, mc)'),('	for i := range sequences {','''invariant len(sequences) == len(old(sequences)) && llEnc != nil && ofEnc != nil && mlEnc != nil && coded(old(sequences), sequences, i)
invariant talliedLL(*old(llEnc), *llEnc, sequences, i) && talliedOF(*old(ofEnc), *ofEnc, sequences, i) && talliedML(*old(mlEnc), *mlEnc, sequences, i)''')]
ONE='go2lean has no two names for the same memory: a state gets the bit writer and the table as parameters'
NIL='go2lean does not tell a slice that is nil from an empty one'
ECUTS+=[('	bw         *bitWriter\n	stateTable []uint16\n','',ONE),('init(bw *bitWriter, ct *cTable, first symbolTransform) {\n	c.bw = bw\n	c.stateTable = ct.stateTable\n	if len(c.stateTable) == 1 {\n		// RLE\n		c.stateTable[0] =','init(ct *cTable, first symbolTransform) {\n	if len(ct.stateTable) == 1 {\n		// RLE\n		ct.stateTable[0] =',ONE),
('	c.state = c.stateTable[lu]\n','	c.state = ct.stateTable[lu]\n',ONE),('func (c *cState) flush(tableLog','func (c *cState) flush(bw *bitWriter, tableLog',ONE),('	c.bw.','	bw.',ONE),
('	b.out = out\n','	b.out = slices.Clone(out)\n','go2lean has no two names for the same memory: the bit writer gets a copy of the output'),('	for i := range nbBytes {\n','	for i := uint8(0); i < nbBytes; i++ {\n','the loop is written as in fse, whose proof it shares'),
('transform == nil','len(transform) == 0',NIL),('for i := range s.ct.symbolTT[:s.symbolLen] {\n','for i := range int(s.symbolLen) {\n',FIRST),('	for i, v := range transform[:s.symbolLen] {\n','	for i := range int(s.symbolLen) {\n		v := transform[i]\n',FIRST)]
ALIGN="""invariant b != nil && b.bitContainer == old(b).bitContainer && aligning(*old(b), b.out, i) && i <= nbBytes
decreases int(nbBytes) - int(i)"""
ELOOPS+=[('	for i := uint8(0); i < nbBytes; i++ {',ALIGN),('		for i := range int(s.symbolLen) {','invariant s != nil && otherwise(*old(s), *s) && s.maxBits == old(s).maxBits && extra(*old(s), *s, transform, i)'),
('	for i := range int(s.symbolLen) {\n		v := transform[i]','invariant s != nil && otherwise(*old(s), *s) && extra(*old(s), *s, transform, i)')]
# The part of encodeBlock from the bit writer to the output.
OWN='go2lean writes no struct that holds pointers: what encodeStream needs of blockEnc are its parameters'
COPY='go2lean has no two names for the same memory: the loop gets copies of the tables, which nothing changes from here on'
ECUTS+=[('	wr := &b.wr\n	wr.reset(b.output)\n\n	var ll, of, ml cState\n','	wr := new(bitWriter)\n	wr.reset(output)\n\n	ll, of, ml := new(cState), new(cState), new(cState)\n',OWN),
('(llBitsTable[:])\n','(slices.Clone(llBitsTable[:]))\n',COPY),('(mlBitsTable[:])\n','(slices.Clone(mlBitsTable[:]))\n',COPY),
('	llTT, ofTT, mlTT := llEnc.ct.symbolTT[:256], ofEnc.ct.symbolTT[:256], mlEnc.ct.symbolTT[:256]\n','	llTT, ofTT, mlTT := slices.Clone(llEnc.ct.symbolTT[:256]), slices.Clone(ofEnc.ct.symbolTT[:256]), slices.Clone(mlEnc.ct.symbolTT[:256])\n',COPY),
('	ofTab, mlTab, llTab := of.stateTable, ml.stateTable, ll.stateTable\n	seqs := sequences\n','	ofTab, mlTab, llTab := slices.Clone(ofEnc.ct.stateTable), slices.Clone(mlEnc.ct.stateTable), slices.Clone(llEnc.ct.stateTable)\n',COPY),
('.init(wr, ','.init(',ONE),*((f'	{x}.flush(',f'	{x}.flush(wr, ',ONE) for x in ('ml','of','ll')),
('	buf := wr.out[:cap(wr.out)]\n','	buf := full(wr.out)\n','go2lean has no capacity: full stands for the output up to its capacity'),('	b.output = wr.out\n','	return wr.out\n',OWN),
('	if debugSequences {\n		println("Encoded seq", seq, s, "codes:", s.llCode, s.mlCode, s.ofCode, "states:", ll.state, ml.state, of.state, "bits:", llB, mlB, ofB)\n	}\n','',RAN)]
# The part of encodeBlock from the number of sequences to the bit writer.
HAND='go2lean writes no struct that holds pointers: what encodeTables needs of blockEnc are its parameters, and it returns the output and the tables'
FRONT=('	// Write the number of sequences\n','\n	// Maybe in block?')
t=open(os.path.join(ROOT,'zstd','blockenc.go')).read(); t=t[t.find(FRONT[0]):t.find(FRONT[1])]
ECUTS=[(m,'',RAN) for m in re.findall(r'^\tif (?:debugEncoder|false) \{\n(?:(?!\t\}).*\n)*\t\}\n',t,re.M)]+ECUTS
ECUTS+=[('	b.output = append(b.output, ','	out = append(out, ',HAND),('	b.genCodes()\n','	b.genCodes(sequences, llCur, ofCur, mlCur)\n',HAND),('	start := len(b.output)\n	b.output, err = ofEnc','	b.output, err = ofEnc',RAN),
('	b.output, err = ','	out, err = ',HAND),('.writeCount(b.output)','.writeCount(out)',HAND),
*((f'b.output[len(b.output):], b.coders.{p}Enc, b.coders.{p}Prev, &fsePredefEnc[{x}], ',f'nil, {p}Cur, {p}Prev, {p}Std, ',HAND+'. chooseComp gets no room for the description that it only measures, where Go has the room behind the output') for p,x in (('ll','tableLiteralLengths'),('of','tableOffsets'),('ml','tableMatchLengths')))]
# The part of encodeBlock that writes the literals section.
PACKFIELDS=['count','Out','OutTable','OutData','srcLen','TableLog','Reuse','WantLogLess','OptimalDepth','ReuseMargin','symbolLen','maxCount','clearCount','actualTableLog','prevTableLog','prevTable','cTable','oldTable','oldTableLog','canRestore']
GIVES='go2lean writes no struct that holds pointers: what encodeLiterals needs of blockEnc are its parameters, and it returns the output'
SWITCH='go2lean has no switch with the case nil: each case is a comparison'
FIRST3='encodeLiterals does not get the 3 bytes for the header of the block'
LITS=('	b.setLitOptions()\n	b.seqMargin = 0\n','	// Sequence compression\n')
t=open(os.path.join(ROOT,'zstd','blockenc.go')).read(); t=t[t.find(LITS[0]):t.find(LITS[1])]
ECUTS=[(m.group(0),'',RAN) for m in re.finditer(r'^(\t+)if debugEncoder \{\n(?:(?!\1\}).*\n)*\1\}\n',t,re.M)]+[(f'	b.output = append(b.output, {x})\n',f'	result = append(result, {y})\n',GIVES) for x,y in (('b.literals...','literals...'),('b.literals[0]','literals[0]'),('out...','out...'))]+ECUTS
for x in ('encodeLits','encodeRawTo'):  # these write blocks of their own
    t=open(os.path.join(ROOT,'zstd','blockenc.go')).read(); t=t[t.find(f'func (b *blockEnc) {x}('):]; ECUTS=[(m.group(0),'',RAN) for m in re.finditer(r'^(\t+)if debugEncoder \{\n(?:(?!\1\}).*\n)*\1\}\n',t[:t.find('\n}\n')],re.M)]+ECUTS
ECUTS=[('encodeLits(lits []byte, raw bool) error {\n','encodeLits(output, lits []byte, raw bool, litEnc, dictLitEnc *huff0Scratch) (result []byte, used bool, failed error) {\n	result = slices.Clone(output)\n',GIVES),
('encodeRLE(val byte, length uint32) {\n','encodeRLE(output []byte, val byte, length uint32) (result []byte) {\n	result = slices.Clone(output)\n',GIVES),
('	b.output = append(b.output, val)\n','	result = append(result, val)\n	return result\n',GIVES),('	b.output = append(b.output, 0)\n','	result = append(result, 0)\n',GIVES),
('		b.litEnc.ReuseMargin = b.dictMargin\n		b.dictLitEnc = nil\n','		litEnc.ReuseMargin = b.dictMargin\n		used = true\n',GIVES+'. Used says that dictLitEnc is nil afterwards'),
*((f'	b.output = append(b.output, lits{x})\n',f'	result = append(result, lits{x})\n',GIVES) for x in ('...','[0]')),
('	b.output = bh.appendTo(b.output)\n','	result = bh.appendTo(result)\n',GIVES)]+ECUTS
ECUTS+=[('huff0.','huff0','what zstd has from the package huff0 is here in this package, with huff0 in front of its name'),('dropUnwrittenTable(reUsed bool)','dropUnwrittenTable(litEnc *huff0Scratch, reUsed bool)',GIVES),('setLitOptions() {','setLitOptions(litEnc *huff0Scratch) {',GIVES),
('b.dropUnwrittenTable(reUsed)','b.dropUnwrittenTable(litEnc, reUsed)',GIVES),('b.setLitOptions()','b.setLitOptions(litEnc)',GIVES),('		b.dictLitEnc = nil\n','',GIVES+'. DictLitEnc is always nil then'),('b.dictLitEnc','dictLitEnc',GIVES),('b.litEnc','litEnc',GIVES),('b.literals','literals',GIVES),
('	b.output = lh.appendTo(b.output)\n','	result = lh.appendTo(result)\n',GIVES),('len(b.output) - bhOffset - 3\n','len(result) - len(output)\n',GIVES+'. '+FIRST3),
*((f'		out, reUsed, err = huff0Compress{n}X({l}, litEnc)\n',f'		packed, again, bad := huff0Compress{n}X({l}, litEnc)\n		out, reUsed, err = slices.Clone(packed), again, bad\n','go2lean has no two names for the same memory: out is a copy of what litEnc.Out has. Nothing writes there until the section has these bytes') for n in '41' for l in ('literals','lits')),
('	switch err {\n','	switch {\n',SWITCH),('	case huff0ErrIncompressible:\n','	case err == huff0ErrIncompressible:\n',SWITCH),('	case huff0ErrUseRLE:\n','	case err == huff0ErrUseRLE:\n',SWITCH),('	case nil:\n','	case err == nil:\n',SWITCH)]
ECONTRACTS|={
'func (b *blockEnc) dropUnwrittenTable(':"""requires b != nil && litEnc != nil && huffReady(*litEnc)
ensures b != nil && litEnc != nil && *b == *old(b) && dropped(*old(litEnc), *litEnc, reUsed, b.highRatio)""",
'func (b *blockEnc) setLitOptions(':"""requires b != nil && litEnc != nil
ensures b != nil && litEnc != nil && *b == *old(b) && alike(*old(litEnc), *litEnc)""",
'func (b *blockEnc) minHuffLits(':"""requires b != nil
ensures b != nil && *b == *old(b) && 6 <= result && result <= 17""",
'func (b *blockEnc) encodeLits(':"""requires b != nil && 0 <= b.dictMargin && b.dictMargin < 1<<16 && len(output) < 1<<36 && len(lits) <= 1<<17
requires litEnc != nil && huffReady(*litEnc) && (dictLitEnc != nil ==> huffReady(*dictLitEnc)) && waits(*litEnc, dictLitEnc, false)
ensures failed == nil && b != nil && *b == *old(b) && len(result) <= len(old(output))+len(lits)+3
ensures litEnc != nil && huffReady(*litEnc) && (dictLitEnc != nil ==> huffEqual(*old(dictLitEnc), *dictLitEnc)) && eq(old(lits), lits)
ensures alone(b.last, *old(litEnc), old(dictLitEnc), *litEnc, used, old(lits), old(output), result)
ensures waits(*litEnc, old(dictLitEnc), used)""",
'func (b *blockEnc) encodeRawTo(':"""requires b != nil && len(dst) < 1<<36 && len(src) < 1<<21
ensures b != nil && *b == *old(b) && eq(old(src), src) && copied(b.last, old(src), old(dst), result)""",
'func (b *blockEnc) encodeRLE(':"""requires b != nil && len(output) < 1<<36 && length < 1<<21
ensures b != nil && *b == *old(b) && repeated(b.last, val, length, old(output), result)""",
}
# encodeBlock itself, and setPrev.
WHOLE='go2lean writes no struct that holds pointers: what encodeBlock needs of blockEnc are its parameters, and it returns the output. Used says that dictLitEnc is nil afterwards, and popped that recentOffsets are prevRecentOffsets'
SNAP='SnappyConverter alone gives encodeBlock no org: requires says that there is one'
TWICE='go2lean has no two names for the same memory: what chooseComp gives back is one of the encoders that it got, and the mode says which'
t=open(os.path.join(ROOT,'zstd','blockenc.go')).read(); t=t[t.find('	// Literals only would code'):t.find('\nconst seqMaxBytes')]
ECUTS=[(m,'',RAN) for m in re.findall(r'^\tif debugEncoder \{\n(?:(?!\t\}).*\n)*\t\}\n',t,re.M)]+ECUTS
ENCODERS=', '.join(p+x for x in ('Cur','Prev','Std') for p in ('ll','of','ml'))
ECUTS+=[('encodeBlock(org []byte, raw, rawAllLits bool) error {\n',f'encodeBlock(output, org, literals []byte, sequences []seq, size int, raw, rawAllLits bool, litEnc, dictLitEnc *huff0Scratch, {ENCODERS} *fseEncoder) (result []byte, used, popped bool, failed error) {{\n	result = slices.Clone(output)\n',WHOLE),
('		return b.encodeLits(literals, rawAllLits)\n','		result, used, failed = b.encodeLits(result, literals, rawAllLits, litEnc, dictLitEnc)\n		return result, used, false, failed\n',WHOLE),
('			b.encodeRLE(org[0], ','			result = b.encodeRLE(result, org[0], ',WHOLE),('+seq.litLen)\n			return nil\n','+seq.litLen)\n			return result, false, false, nil\n',WHOLE),
('		if org == nil {\n			return errIncompressible\n		}\n','',SNAP),(' && org != nil && ',' && ',SNAP),
('			litEnc.RestorePrevTable()\n		}\n		return b.encodeLits(org, rawAllLits)\n','			litEnc.RestorePrevTable()\n		}\n		result, _, failed = b.encodeLits(result, org, rawAllLits, litEnc, nil)\n		return result, used, popped, failed\n',WHOLE),
('		return b.encodeLits(org, rawAllLits)\n','		result, used, failed = b.encodeLits(result, org, rawAllLits, litEnc, dictLitEnc)\n		return result, used, popped, failed\n',WHOLE),
('b.popOffsets()\n','popped = true\n',WHOLE),('	var lh literalsHeader\n	bh.setLast(','	bh.setLast(',GIVES),('	result = bh.appendTo(result)\n\n	var (\n		out            []byte\n		reUsed, single bool\n		err            error\n	)\n','	result = bh.appendTo(result)\n',GIVES),
('b.size','size',WHOLE),('		b.output = b.output[:bhOffset]\n','		result = slices.Clone(result[:bhOffset])\n',WHOLE),('		b.output = b.encodeRawTo(b.output[:bhOffset], org)\n','		result = slices.Clone(result[:bhOffset])\n		result = b.encodeRawTo(result, org)\n',WHOLE),
('len(b.output)-bhOffset','len(result)-bhOffset',WHOLE),('len(b.output)-3-bhOffset','len(result)-3-bhOffset',WHOLE),('bhOffset := len(b.output)','bhOffset := len(output)',WHOLE),
('	_ = bh.appendTo(b.output[bhOffset:bhOffset])\n','	top := make([]byte, 0, 3)\n	top = bh.appendTo(top)\n	result[bhOffset], result[bhOffset+1], result[bhOffset+2] = top[0], top[1], top[2]\n','go2lean has no two names for the same memory: appendTo writes to the 3 bytes that are there, and here their new values are put there'),
('	b.coders.setPrev(llEnc, mlEnc, ofEnc)\n','	compareSwap(llMode, llCur, llPrev)\n	compareSwap(mlMode, mlCur, mlPrev)\n	compareSwap(ofMode, ofCur, ofPrev)\n',TWICE),
('	compareSwap := func(used *fseEncoder, current, prev **fseEncoder) {\n','func compareSwap(mode seqCompMode, current, prev *fseEncoder) {\n',TWICE),
('*prev, *current = *current, *prev\n','other := apart(prev)\n			put(prev, current)\n			put(current, other)\n','go2lean has no two names for the same memory, not even while two encoders are exchanged: each gets a copy'),('if *current == used {\n','if mode == compModeRLE || mode == compModeFSE {\n',TWICE),('if used == *prev {\n','if mode == compModeRepeat {\n',TWICE),
('			c := *current\n			p := *prev\n			c.reUsed = false\n			p.reUsed = true\n','			current.reUsed = false\n			prev.reUsed = true\n',TWICE),
('		prevEnc := *prev\n		prevEnc.symbolLen = 0\n','		prev.symbolLen = 0\n',TWICE)]
BLOCKS=['func (b *blockEnc) '+x+'(' for x in ('encodeLits','encodeRawTo','encodeRLE')]
HUFFED=['func (b *blockEnc) dropUnwrittenTable(','func (b *blockEnc) setLitOptions(','func (b *blockEnc) minHuffLits(']
E=Package('encgo','zstd',['blockenc.go','bitwriter.go','fse_encoder.go','seqdec.go','fse_decoder.go','seqenc.go','fse_predefined.go','blockdec.go','zstd.go'],ECUTS,ELOOPS,ECONTRACTS)
E.write('encode.go','import "slices"\n',E.find('^const seqMaxBytes = .*$','seqMaxBytes').group(0)+'\n',*(E.decl(f'type {t} struct') for t in ('symbolTransform','seq','bitState')),
'''// encodeSeqs is the loop of encode that writes the sequences, as a function of its own: its parameters are the variables that encode has there,
// and wrOut is wr.out up to its capacity.
//
'''+lean(f'''requires -1 <= seq && seq < len(seqs) && len(seqs) < 1<<40
requires 0 <= w.pos && w.pos <= len(wrOut) && len(wrOut) < 1<<45 && w.nb <= 37 && few(w)
requires len(ofTT) == 256 && len(mlTT) == 256 && len(llTT) == 256 && len(ofTab) <= 512 && len(mlTab) <= 512 && len(llTab) <= 512
requires {FIT}
ensures 0 <= w2.pos && w2.pos <= len(out)
ensures wrote(seqs, -1, seq, {TA}, ofState, mlState, llState, old(wrOut), w, ofState2, mlState2, llState2, out, w2)''')+
f'''func encodeSeqs(seqs []seq, seq int, wrOut []byte, w bitState, {TT}, ofState, mlState, llState uint16) (out []byte, w2 bitState, ofState2, mlState2, llState2 uint16) {{
	buf := slices.Clone(wrOut)
'''+E.piece('	for seq >= 0 {\n		n := (len(buf)','	wr.bitContainer, wr.nBits, wr.out =')+'''	return buf, w, ofState, mlState, llState
}
''')
KEPT=' && '.join(f'extended({i}, *old({x}), *{x})' for i,x in enumerate(('llEnc','ofEnc','mlEnc')))
E.write('stream.go','import "slices"\n','const (\n'+'\n'.join(map(E.const,('maxLLCode','maxMLCode')))+'\n)\n',*(E.find(rf'^var {v} = (?:.*\n)*?.*\}}$',v).group(0)+'\n' for v in ('llBitsTable','mlBitsTable')),
'''// encodeStream is the part of encodeBlock that writes the bitstream of the sequences, as a function of its own.
//
'''+lean(f'''requires 1 <= len(sequences) && len(sequences) <= 65535 && named(sequences) && len(output) < 1<<38
requires llEnc != nil && ofEnc != nil && mlEnc != nil && suits(0, *llEnc, sequences) && suits(1, *ofEnc, sequences) && suits(2, *mlEnc, sequences)
ensures llEnc != nil && ofEnc != nil && mlEnc != nil && {KEPT}
ensures said(old(output), result, old(sequences), *old(llEnc), *old(ofEnc), *old(mlEnc))''')+
'''func encodeStream(output []byte, sequences []seq, llEnc, ofEnc, mlEnc *fseEncoder) []byte {
'''+E.piece('	wr := &b.wr','	for seq >= 0 {\n		n := (len(buf)')+f'''	buf, w, ofState, mlState, llState = encodeSeqs(sequences, seq, buf, w, {TA}, ofState, mlState, llState)
'''+E.piece('	wr.bitContainer, wr.nBits, wr.out =','\n	// Literals only would code')+'}\n')
PARTS=('ll','of','ml'); each=lambda f: ' && '.join(f(i,p) for i,p in enumerate(PARTS)); errs='		return err\n'
front=E.piece(*FRONT)
if front.count(errs)!=6: die('zstd no longer has six places in encodeBlock, between the number of sequences and the bit writer, that return an error')
E.write('tables.go','import "slices"\n','''// encodeTables is the part of encodeBlock that writes what stands in front of the bitstream of the sequences, as a function of its own.
// Cur are the encoders for new tables, Prev those of the block before, and Std those of Predefined_Mode.
//
'''+lean('requires b != nil && b.seqMargin < 1<<19 && 1 <= len(sequences) && len(sequences) <= 65535 && small(sequences) && len(output) < 1<<37\n'
+'\n'.join(f'requires {p}Cur != nil && {p}Prev != nil && {p}Std != nil && blank(*{p}Cur) && standing({i}, *{p}Prev) && standard({i}, *{p}Std)' for i,p in enumerate(PARTS))
+'\nensures err == nil && b != nil && *b == *old(b) && len(sequences) == len(old(sequences)) && allCoded(old(sequences), sequences) && named(sequences) && len(result) < 1<<38\n'
+'\n'.join(f'''ensures {p}Cur != nil && {p}Prev != nil && {p}Std != nil && blank(*{p}Cur) && equal(*old({p}Prev), *{p}Prev) && equal(*old({p}Std), *{p}Std) && {p} != nil && suits({i}, *{p}, sequences)
ensures {p}M <= 3 && ({p}M == compModePredefined ==> equal(*{p}, *{p}Std)) && ({p}M == compModeRLE || {p}M == compModeFSE ==> equal(*{p}, *{p}Cur)) && ({p}M == compModeRepeat ==> equal(*{p}, *{p}Prev))''' for i,p in enumerate(PARTS))
+'\nensures fronted(old(output), result, sequences, *llPrev, *ofPrev, *mlPrev, *ll, *of, *ml)')+
'''func (b *blockEnc) encodeTables(output []byte, sequences []seq, llCur, ofCur, mlCur, llPrev, ofPrev, mlPrev, llStd, ofStd, mlStd *fseEncoder) (result []byte, ll, of, ml *fseEncoder, llM, ofM, mlM seqCompMode, err error) {
	out := slices.Clone(output)
'''+front.replace(errs,'		return out, nil, nil, nil, 0, 0, 0, err\n')+'	return out, llEnc, ofEnc, mlEnc, llMode, ofMode, mlMode, nil\n}\n')
E0=Package('encgo','huff0',['huff0.go','compress.go'],[],[],{})
def huff0(t,tab=''): return re.sub(rf'(?<![\w.{tab}])(Scratch|cTable|cTableEntry|ReusePolicy\w*|ErrIncompressible|ErrUseRLE)\b',r'huff0\1',t)  # with tab, not the name of a field
lits=E.piece(*LITS)
if lits.count('		return err\n')!=1: die('zstd no longer has one place in encodeBlock, where it writes the literals, that returns an error')
E.write('lits.go','import (\n\t"errors"\n\t"slices"\n)\n','const maxSymbolValue = 255\n','var (\n'+huff0('\n'.join(E0.find(rf'^\t{n}\s+= .*$',n).group(0) for n in ('ErrIncompressible','ErrUseRLE')))+'\n)\n',
 huff0(E0.line('type ReusePolicy '))+'\n',huff0(E0.find(r'^const \(\n\t// ReusePolicyAllow(?:.*\n)*?\)$','the policies').group(0))+'\n',huff0(E0.decl('type cTableEntry struct')),huff0(E0.decl('type cTable ')),
 "// huff0Scratch has the fields of huff0's Scratch that Compress1X and Compress4X use.\n"+huff0('type Scratch struct {\n'+E0.fields('Scratch',PACKFIELDS)+'\n}\n','\t'),
 E.find(r'^const \(\n\tliteralsBlockRaw(?:.*\n)*?\)$','literalsBlockRaw').group(0)+'\n',*map(E.fn,HUFFED),
'''// encodeLiterals is the part of encodeBlock that writes the literals section, as a function of its own. DictLitEnc is the table of the dictionary, if no block has used one yet. It is nil afterwards.
// HuffSection is the size of the section if it is compressed, and else 0. NewTable says that huff0 made a new table, even if the section doesn't use it.
//
'''+lean("""requires b != nil && 0 <= b.dictMargin && b.dictMargin < 1<<16 && len(output) < 1<<36 && len(literals) <= 1<<17
requires litEnc != nil && huffReady(*litEnc) && (dictLitEnc != nil ==> huffReady(*dictLitEnc))
ensures err == nil && b != nil && b.highRatio == old(b).highRatio && b.ultra == old(b).ultra && b.last == old(b).last && b.dictMargin == old(b).dictMargin && b.seqMargin < 1<<19
ensures litEnc != nil && huffReady(*litEnc) && (dictLitEnc != nil ==> huffEqual(*old(dictLitEnc), *dictLitEnc)) && eq(old(literals), literals)
ensures len(result) <= len(old(output))+len(literals)+3 && 0 <= huffSection && (huffSection > 0 ==> len(literals) > 0 && huffSection == len(result)-len(old(output)))
ensures littered(*old(litEnc), old(dictLitEnc), *litEnc, old(literals), old(output), result)
ensures undone(*old(litEnc), old(dictLitEnc), *litEnc, newTable)""")+
'''func (b *blockEnc) encodeLiterals(output, literals []byte, raw bool, litEnc, dictLitEnc *huff0Scratch) (result []byte, huffSection int, newTable bool, err error) {
	result = slices.Clone(output)
	var lh literalsHeader
	var (
		out            []byte
		reUsed, single bool
	)
'''+lits.replace('		return err\n','		return result, 0, false, err\n').replace('	newTable := ','	newTable = ').replace('	huffSection := 0\n','	huffSection = 0\n')+'	return result, huffSection, newTable, nil\n}\n')
E0.done()
def returns(t):
    """encodeLits returns what it has in blockEnc."""
    if t.count('return nil\n')!=4 or t.count('return err\n')!=1: die('zstd: encodeLits no longer returns nil in four places and an error in one')
    return t.replace('return nil\n','return result, used, nil\n').replace('return err\n','return result, used, err\n')
def returned(t):
    """The end of encodeBlock returns the same."""
    if t.count('return nil\n')!=2: die('zstd: encodeBlock no longer returns nil in two places behind the bitstream')
    return t.replace('return nil\n','return result, used, popped, nil\n')
E.write('blocks.go','import "slices"\n',E.find(r'^const \(\n\tblockTypeRaw(?:.*\n)*?\)$','blockTypeRaw').group(0)+'\n',returns(E.fn(BLOCKS[0])),*map(E.fn,BLOCKS[1:]))
part=lambda s: '\n'.join(s.replace('@',str(i)).replace('$',p) for i,p in enumerate(PARTS))
order='	compareSwap(ll, &s.llEnc, &s.llPrev)\n	compareSwap(ml, &s.mlEnc, &s.mlPrev)\n	compareSwap(of, &s.ofEnc, &s.ofPrev)\n}\n'
if E.find(r'^func \(s \*seqCoders\) setPrev\((?:.*\n)*?\}\n','setPrev').group(0).count(order)!=1 or 'func (s *seqCoders) setPrev(ll, ml, of *fseEncoder) {\n	compareSwap :=' not in E.find(r'^func \(s \*seqCoders\) setPrev\((?:.*\n)*?\}\n','setPrev').group(0): die('zstd: setPrev no longer calls compareSwap for each of its three encoders, and does no more')
CUTTING=[l for f in sorted(os.listdir(os.path.join(ROOT,'zstd'))) if f.endswith('.go') and not f.endswith('_test.go') for l in (re.sub(r'//.*','',l).strip() for l in open(os.path.join(ROOT,'zstd',f))) if 'testCuts' in l]
if CUTTING!=['testCuts []int','if p.seqs < splitMinSeqs && b.testCuts == nil {','cuts := b.testCuts']: die('zstd: the lines that say testCuts have changed. The proofs leave it out, because only tests set it.')
if E.find(r'^func \(b \*blockEnc\) popOffsets\((?:.*\n)*?\}\n','popOffsets').group(0)!='func (b *blockEnc) popOffsets() {\n\tb.recentOffsets = b.prevRecentOffsets\n}\n': die('zstd: popOffsets no longer only goes back to prevRecentOffsets, which popped stands for')
ALL9=lambda f: ', '.join(f.replace('$',p) for p in PARTS)
E.write('block.go','import "slices"\n','const '+E.const('zstdMinMatch').strip()+'\n','// compareSwap is the function that setPrev calls for each of the three parts.\n//\n'+lean("""requires current != nil && prev != nil && mode <= 3
ensures current != nil && prev != nil && swapped(mode, *old(current), *old(prev), *current, *prev)""")+E.piece('	compareSwap := func(','	compareSwap(ll,'),
'// encodeBlock encodes the block as one block.\n//\n'+lean('requires b != nil && 0 <= b.dictMargin && b.dictMargin < 1<<16 && len(output) < 1<<35 && len(org) <= 1<<17 && size == len(org) && made(org, literals, sequences)\n'
+'requires litEnc != nil && huffReady(*litEnc) && (dictLitEnc != nil ==> huffReady(*dictLitEnc)) && waits(*litEnc, dictLitEnc, false)\n'
+part('requires $Cur != nil && $Prev != nil && $Std != nil && blank(*$Cur) && previous(@, *$Prev) && standard(@, *$Std)')
+'\nensures failed == nil && b != nil && b.highRatio == old(b).highRatio && b.ultra == old(b).ultra && b.last == old(b).last && b.dictMargin == old(b).dictMargin && len(result) <= len(old(output))+len(org)+3\n'
+'ensures litEnc != nil && huffReady(*litEnc) && (dictLitEnc != nil ==> huffEqual(*old(dictLitEnc), *dictLitEnc)) && eq(old(org), org) && eq(old(literals), literals) && numbered(old(sequences), sequences) && waits(*litEnc, old(dictLitEnc), used)\n'
+part('ensures $Cur != nil && $Prev != nil && $Std != nil && blank(*$Cur) && previous(@, *$Prev) && equal(*old($Std), *$Std)')
+f'\nensures blocked(b.last, *old(litEnc), old(dictLitEnc), *litEnc, used, popped, {ALL9("*old($Prev)")}, {ALL9("*$Prev")}, org, literals, old(sequences), old(output), result)')
+E.piece('func (b *blockEnc) encodeBlock(',LITS[0])+f"""	result, huffSection, newTable, err := b.encodeLiterals(result, literals, raw, litEnc, dictLitEnc)
	if err != nil {{
		return result, used, false, err
	}}
	used = dictLitEnc != nil
	result, ll, of, ml, llMode, ofMode, mlMode, err := b.encodeTables(result, sequences, {ENCODERS})
	if err != nil {{
		return result, used, false, err
	}}
	llEnc, ofEnc, mlEnc := apart(ll), apart(of), apart(ml)
	result = encodeStream(result, sequences, llEnc, ofEnc, mlEnc)
	own(llMode, llCur, llEnc)
	own(ofMode, ofCur, ofEnc)
	own(mlMode, mlCur, mlEnc)

"""+returned(E.piece('	// Literals only would code','}\n\nconst seqMaxBytes'))+'}\n')
# encode, which writes a block as one or in parts.
WRITTEN='the sequence is written by its index, where Go has a pointer to it'
MEMORY='go2lean has no two names for the same memory'
SAVING='go2lean writes no struct that holds pointers: what save keeps is a struct of its own, and what is of blockEnc is a parameter'
GUESS='the estimates only choose where a block is cut: estLits and estSeqs stand for them, and can be any number'
LOOPED='go2lean has no range over what the loop writes to, or over a part of an array: the loop goes by the index'
INBLOCK=lambda tail: f'b.encodeBlock({tail}, raw, rawAllLits, litEnc, dictLitEnc, {ENCODERS})'
WHOLLY=lambda out: f'result, used, _, failed = {INBLOCK(f"{out}, org, literals, sequences, size")}\n'
SCUTS=[('huff0.','huff0','what zstd has from the package huff0 is here in this package, with huff0 in front of its name'),
('func (b *blockEnc) estPart(','func (sp *blockSplit) estPart(literals []byte, ',WHOLE),('	sp := b.split\n','',WHOLE),('b.estLits(b.literals[','estLits(literals[',GUESS),('b.estSeqs(','estSeqs(',GUESS),
('func (b *blockEnc) splitRange(','func (sp *blockSplit) splitRange(literals []byte, ',WHOLE),
('func (b *blockEnc) splitParts(','func (sp *blockSplit) splitParts(literals []byte, seqs []seq, whole int, ',WHOLE),('raw bool) []blockPart {\n','raw bool) {\n',WHOLE),
('	seqs := b.sequences\n','',WHOLE),('size: b.size}','size: whole}',WHOLE),('lits: len(b.literals)','lits: len(literals)',WHOLE),
('	sp.parts = append(sp.parts[:0], p)\n','	sp.parts = []blockPart{p}\n','the parts are new, where zstd uses old memory again'),
(' && b.testCuts == nil {\n',' {\n','only tests set testCuts'),
('	return sp.parts\n}\n','}\n',WHOLE),('return sp.parts\n','return\n',WHOLE),
('		q := &seqs[i]\n','',WRITTEN),('int(q.litLen)','int(seqs[i].litLen)',WRITTEN),
('		q.llCode, q.mlCode, q.ofCode = llCode(q.litLen), mlCode(q.matchLen), ofCode(q.offset)\n','		seqs[i].llCode, seqs[i].mlCode, seqs[i].ofCode = llCode(seqs[i].litLen), mlCode(seqs[i].matchLen), ofCode(seqs[i].offset)\n',WRITTEN),
('''	cuts := b.testCuts
	if cuts == nil {
		src := b.dictLitEnc
		sp.litReuse = src != nil || b.litEnc.Reuse != huff0ReusePolicyNone
		if src == nil {
			src = b.litEnc
		}
		if sp.litReuse {
			sp.lit.TransferCTable(src)
		}
		sp.lit.OptimalDepth = b.ultra
		sp.cuts = sp.cuts[:0]
		b.splitRange(seqs, 0, len(seqs), b.estPart(seqs, 0, len(seqs), raw), raw)
		cuts = sp.cuts
	}
''','''	sp.cuts = sp.cuts[:0]
	b.splitRange(seqs, 0, len(seqs), b.estPart(seqs, 0, len(seqs), raw), raw)
	cuts := slices.Clone(sp.cuts)
''',GUESS+'. What is left out here is their memory, and testCuts, which only tests set'),
('b.splitRange(','sp.splitRange(literals, ',WHOLE),('b.estPart(','sp.estPart(literals, ',WHOLE),
('	for _, c := range cuts {\n','	for i := range cuts {\n		c := cuts[i]\n',LOOPED),
('		for _, x := range seqs[a:c] {\n			q.size += int(x.matchLen)\n','		for k := range c - a {\n			q.size += int(seqs[a+k].matchLen)\n',LOOPED),
('save(b *blockEnc) {\n','save(kept *splitSaved, litEnc *huff0Scratch, llPrev, ofPrev, mlPrev *fseEncoder) {\n',SAVING),
('sp.litPrev.TransferCTable(b.litEnc)','kept.litPrev.TransferCTable(litEnc)',SAVING),('	sp.reuse, sp.dictLit = b.litEnc.Reuse, b.dictLitEnc\n','	kept.reuse = litEnc.Reuse\n',SAVING),
*((f'sp.{x}Prev.copyFrom(b.coders.{x}Prev)',f'put(&kept.{x}Prev, {x}Prev)',SAVING) for x in PARTS),
('restore(b *blockEnc) {\n','restore(kept *splitSaved, sequences []seq, litEnc *huff0Scratch, llPrev, ofPrev, mlPrev *fseEncoder) {\n',SAVING),
('b.litEnc.TransferCTable(&sp.litPrev)','litEnc.TransferCTable(&kept.litPrev)',SAVING),('	b.litEnc.Reuse, b.dictLitEnc = sp.reuse, sp.dictLit\n','	litEnc.Reuse = kept.reuse\n',SAVING),
*((f'b.coders.{x}Prev.copyFrom(&sp.{x}Prev)',f'put({x}Prev, &kept.{x}Prev)',SAVING) for x in PARTS),
('	for _, o := range sp.offsets {\n','	for i := range sp.offsets {\n		o := sp.offsets[i]\n',LOOPED),('b.sequences[o[0]]','sequences[o[0]]',WHOLE),
('cRep, dRep [3]uint32) ([3]uint32, [3]uint32) {\n','cRep, dRep [3]uint32) (c2, d2 [3]uint32) {\n','the contract needs names for the results'),
# encode
('encode(org []byte, raw, rawAllLits bool) error {\n	if !b.postSplit {\n		return b.encodeBlock(org, raw, rawAllLits)\n	}\n	if b.split == nil {\n		b.split = newBlockSplit()\n	}\n',
 f'encode(postSplit bool, sp *blockSplit, kept *splitSaved, output, org, literals []byte, sequences []seq, size int, startReps [3]uint32, raw, rawAllLits bool, litEnc, dictLitEnc *huff0Scratch, {ENCODERS} *fseEncoder) (result []byte, used bool, failed error) {{\n	if !postSplit {{\n		{WHOLLY("output")}		return result, used, failed\n	}}\n',WHOLE+'. SP is there already'),
('	parts := b.splitParts(raw)\n	if len(parts) == 1 {\n		return b.encodeBlock(org, raw, rawAllLits)\n	}\n',f'	sp.splitParts(literals, sequences, size, raw)\n	if len(sp.parts) == 1 {{\n		{WHOLLY("output")}		return result, used, failed\n	}}\n',WHOLE),
('	sp.save(b)\n	lits, seqs, size, last := b.literals, b.sequences, b.size, b.last\n	pushed, parsed := b.prevRecentOffsets, b.recentOffsets\n	start := len(b.output)\n','	sp.save(kept, litEnc, llPrev, ofPrev, mlPrev)\n	start := len(output)\n',WHOLE),
('b.startReps, b.startReps','startReps, startReps',WHOLE),('	for i, q := range parts {\n','	for i := range sp.parts {\n		q := sp.parts[i]\n',LOOPED),('len(parts)-1','len(sp.parts)-1',LOOPED),
('		b.literals, b.sequences, b.size = lits[l:l+q.lits], seqs[s:s+q.seqs], q.size\n','		part := slices.Clone(sequences[s : s+q.seqs])\n',MEMORY+': the sequences of a part are a copy, and go back behind encodeBlock'),
('		b.prevRecentOffsets = dRep\n		cRep, b.recentOffsets = sp.resolveReps(b.sequences, s, cRep, dRep)\n		hdr := len(b.output)\n','		prevRecentOffsets := dRep\n		var recentOffsets [3]uint32\n		cRep, recentOffsets = sp.resolveReps(part, s, cRep, dRep)\n		hdr := len(result)\n',WHOLE),
('		if err := b.encodeBlock(org[o:o+q.size], raw, rawAllLits); err != nil {\n			b.literals, b.sequences = lits, seqs\n			return err\n		}\n',
 f'		var gone, popped bool\n		result, gone, popped, failed = b.encodeBlock(result, org[o:o+q.size], literals[l:l+q.lits], part, q.size, raw, rawAllLits, litEnc, unused(dictLitEnc, used), {ENCODERS})\n		copy(sequences[s:], part)\n		if failed != nil {{\n			return result, used, failed\n		}}\n		if gone {{\n			used = true\n		}}\n		if popped {{\n			recentOffsets = prevRecentOffsets\n		}}\n',WHOLE+'. Unused is dictLitEnc after the parts so far'),
('b.output[hdr]','result[hdr]',WHOLE),('dRep = b.recentOffsets','dRep = recentOffsets',WHOLE),
('	b.literals, b.sequences, b.size, b.last = lits, seqs, size, last\n	b.prevRecentOffsets, b.recentOffsets = pushed, dRep\n','	b.last = last\n',WHOLE+'. The repeated offsets behind the block are not in the contract'),
('	if len(b.output)-start <= len(org)+3 {\n		return nil\n	}\n','	if len(result)-start <= len(org)+3 {\n		return result, used, nil\n	}\n',WHOLE),
('	b.output = b.output[:start]\n	sp.restore(b)\n	b.recentOffsets = parsed\n	return b.encodeBlock(org, raw, rawAllLits)\n',f'	result = slices.Clone(result[:start])\n	sp.restore(kept, sequences, litEnc, llPrev, ofPrev, mlPrev)\n	{WHOLLY("result")}	return result, used, failed\n',WHOLE)]
DLIT='(dictLitEnc != nil ==> huffEqual(*old(dictLitEnc), *dictLitEnc))'
STAY='b.highRatio == old(b).highRatio && b.ultra == old(b).ultra && b.dictMargin == old(b).dictMargin'
THREE=lambda k,std: part(k+' $Cur != nil && $Prev != nil && $Std != nil && blank(*$Cur) && previous(@, *$Prev) && '+std)
SAME='equal(*old($Std), *$Std)'
ENC3='llPrev != nil && ofPrev != nil && mlPrev != nil'
FROM=f'*old(litEnc), old(dictLitEnc), *litEnc, used, {ALL9("*old($Prev)")}, {ALL9("*$Prev")}, startReps'
GETS='b != nil && 0 <= b.dictMargin && b.dictMargin < 1<<16 && len(output) < 1<<34 && len(org) <= 1<<17'
TABLES='litEnc != nil && huffReady(*litEnc) && (dictLitEnc != nil ==> huffReady(*dictLitEnc)) && waits(*litEnc, dictLitEnc, false)\n'+THREE('requires','standard(@, *$Std)')
SPLITC={
'func ultraNewRep(':'requires len(r) == 3 && 1 <= offBase\nensures pushed(old(r), offBase, ll0, result)',
'func repOffset(':'requires len(r) == 3 && 1 <= offBase && offBase <= 3\nensures meant(r, offBase, ll0, result)',
'func (sp *blockSplit) resolveReps(':'''requires sp != nil && len(cRep) == 3 && len(dRep) == 3 && near(cRep) && near(dRep) && followed(seqs, cRep) && 0 <= first && first < 1<<20 && len(seqs) < 1<<20 && len(sp.offsets) < 1<<20
ensures sp != nil && len(c2) == 3 && len(d2) == 3 && near(c2) && near(d2) && settled(old(seqs), seqs, 1<<40, old(cRep), old(dRep), c2, d2)
ensures noted(*old(sp), *sp, old(seqs), seqs, first, 1<<40)''',
'func (b *blockEnc) estPart(':'requires sp != nil && 0 <= a && a < e && e <= len(seqs) && len(seqs) < 1<<20 && located(*sp, literals, seqs)',
'func (b *blockEnc) splitRange(':'''requires sp != nil && 0 <= a && a <= e && e <= len(seqs) && len(seqs) < 1<<20 && located(*sp, literals, seqs)
ensures sp != nil && rising(*old(sp), *sp, a, e)
decreases e - a''',
'func (b *blockEnc) splitParts(':'''requires sp != nil && len(seqs) < 1<<20 && small(seqs) && measured(seqs, literals, whole)
ensures sp != nil && numbered(old(seqs), seqs) && parted(seqs, literals, whole, *sp)''',
'func (sp *blockSplit) save(':f'''requires sp != nil && kept != nil && able(kept.litPrev) && litEnc != nil && able(*litEnc) && {ENC3}
ensures sp != nil && kept != nil && able(kept.litPrev) && saved(*kept, *old(litEnc), {ALL9("*old($Prev)")}) && emptied(*old(sp), *sp)
ensures litEnc != nil && {ENC3} && huffEqual(*old(litEnc), *litEnc) && equal(*old(llPrev), *llPrev) && equal(*old(ofPrev), *ofPrev) && equal(*old(mlPrev), *mlPrev)''',
'func (sp *blockSplit) restore(':f'''requires sp != nil && kept != nil && able(kept.litPrev) && litEnc != nil && huffReady(*litEnc) && {ENC3} && within(*sp, sequences) && len(sp.offsets) < 1<<20
ensures sp != nil && kept != nil && able(kept.litPrev) && litEnc != nil && huffReady(*litEnc) && {ENC3} && saved(*old(kept), *litEnc, {ALL9("*$Prev")}) && putBack(*old(sp), old(sequences), sequences, 1<<40)''',
'func (b *blockEnc) encode(':f'''requires {GETS} && size == len(org) && made(org, literals, sequences)
requires postSplit ==> len(startReps) == 3 && near(startReps) && parsed(startReps, org, literals, sequences) && sp != nil && kept != nil && able(kept.litPrev)
requires {TABLES}
ensures failed == nil && b != nil && {STAY} && b.last == old(b).last && len(result) <= len(old(output))+len(org)+3
ensures old(sp) != nil && old(kept) != nil && able(old(kept).litPrev) ==> sp != nil && kept != nil && able(kept.litPrev)
ensures litEnc != nil && huffReady(*litEnc) && {DLIT} && eq(old(org), org) && eq(old(literals), literals) && waits(*litEnc, old(dictLitEnc), used)
{THREE("ensures",SAME)}
ensures splits(b.last, postSplit, {FROM}, org, literals, old(sequences), old(output), result)'''}
PARTED=f'''requires {GETS} && len(sequences) < 1<<17 && len(startReps) == 3 && near(startReps) && parsed(startReps, org, literals, sequences) && small(sequences)
requires sp != nil && len(sp.offsets) == 0 && leftover(*sp, 0, org, literals, sequences, 0, 0, 0)
requires {TABLES}
ensures failed == nil && b != nil && {STAY} && b.last == old(b).last && len(result) < 1<<35
ensures sp != nil && rewritten(*old(sp), *sp, old(sequences), sequences, 1<<40)
ensures litEnc != nil && huffReady(*litEnc) && {DLIT} && eq(old(org), org) && eq(old(literals), literals) && waits(*litEnc, old(dictLitEnc), used)
{THREE("ensures",SAME)}
ensures completed(b.last, {FROM}, org, literals, old(sequences), old(output), result)'''
SLOOPS=[('	for i := range sp.parts {',f'''invariant b != nil && {STAY} && sp != nil && rewritten(*old(sp), *sp, old(sequences), sequences, s) && len(cRep) == 3 && len(dRep) == 3 && near(cRep) && near(dRep)
invariant litEnc != nil && huffReady(*litEnc) && {DLIT} && waits(*litEnc, old(dictLitEnc), used)
{THREE("invariant",SAME)}
invariant 0 <= s && s <= len(old(sequences)) && 0 <= o && o <= len(org) && i <= s+1 && len(result) <= len(old(output))+o+3*i
invariant i < len(sp.parts) ==> i <= s && leftover(*sp, i, org, literals, old(sequences), s, l, o) && ongoing({FROM}, cRep, dRep, org, literals, old(sequences), s, l, o, old(output), result)
invariant i == len(sp.parts) ==> completed(last, {FROM}, org, literals, old(sequences), old(output), result)'''),
('	for i := range cuts {','invariant sp != nil && 0 <= a && a <= len(seqs) && parting(seqs, a, lits, size, *sp) && behindCut(cuts, i, a, seqs) && located(*sp, literals, seqs)'),
('		for k := range c - a {','invariant adding(seqs, a, c, k, *sp, q)'),
('	for i := range sp.offsets {','invariant sp != nil && len(sequences) == len(old(sequences)) && putBack(*sp, old(sequences), sequences, i)')]
RESOLVE='''invariant sp != nil && len(cRep) == 3 && len(dRep) == 3 && near(cRep) && near(dRep) && settled(old(seqs), seqs, i, old(cRep), old(dRep), cRep, dRep)
invariant noted(*old(sp), *sp, old(seqs), seqs, first, i)'''
LOCATE='invariant sp != nil && numbered(old(seqs), seqs) && locating(*sp, seqs, i, l) && parted(seqs, literals, whole, *sp)'
SLOOPS+=[('	for i := range seqs {\n		s := &seqs[i]',RESOLVE),('	for i := range seqs {\n		sp.litAt = append(sp.litAt, l)',LOCATE)]
SP=Package('encgo','zstd',['blockenc.go','enc_ultra.go'],SCUTS,SLOOPS,SPLITC)
whole=SP.fn('func (b *blockEnc) encode('); a,z=whole.index('	// The parse continues cRep'),whole.index('	b.last = last\n')
SP.write('split.go','import "slices"\n','const (\n'+SP.const('splitMinSeqs')+'\n'+SP.const('splitMaxCuts')+'\n)\n',SP.decl('type blockPart struct'),
 '// blockSplit has the fields of zstd\'s blockSplit that choose the parts. The estimates have the others, and save.\ntype blockSplit struct {\n'+SP.fields('blockSplit',['parts','cuts','litAt','offsets'])+'\n}\n',
 '// splitSaved has the fields of zstd\'s blockSplit that keep the state before the block, to write it as one block after all.\ntype splitSaved struct {\n'+SP.cut(SP.fields('blockSplit',['litPrev','reuse','llPrev, ofPrev, mlPrev']))+'\n}\n',
 *map(SP.fn,[x for x in SPLITC if x!='func (b *blockEnc) encode(']),
 '// encodeParts is the loop of encode, as a function of its own.\n//\n'+lean(PARTED)+f'func (b *blockEnc) encodeParts(sp *blockSplit, output, org, literals []byte, sequences []seq, startReps [3]uint32, raw, rawAllLits bool, litEnc, dictLitEnc *huff0Scratch, {ENCODERS} *fseEncoder) (result []byte, used bool, failed error) {{\n	result = slices.Clone(output)\n	last := b.last\n'+whole[a:z]+'	b.last = last\n	return result, used, nil\n}\n',
 whole[:a]+f'	result, used, failed = b.encodeParts(sp, output, org, literals, sequences, startReps, raw, rawAllLits, litEnc, dictLitEnc, {ENCODERS})\n	if failed != nil {{\n		return result, used, failed\n	}}\n'+whole[z+len('	b.last = last\n'):])
SP.done()
# encodeAll, which writes a whole file.
ALONE='what encodeAll uses of the Encoder, the match finder and its block are parameters, as in encodeBlock'
FINDER='the match finder is not proved: parse stands for its Reset, Encode and EncodeNoHist, and begin for what each Reset does to the block and its encoders'
SUMMED='hashed stands for the checksum of all bytes that the CRC got: the whole input'
ANYTHING='random stands for what crypto/rand gives, and stale for old memory. If crypto/rand fails, zstd panics'
FINDING=lambda blocks,org: f'literals, parsed, startReps, postSplit := f.parse(b, d, window, {blocks}, {org})\n		sequences := slices.Clone(parsed)\n'
STATE=f'b *blockEnc, sp *blockSplit, kept *splitSaved, litEnc *huff0Scratch, {ENCODERS} *fseEncoder'
HANDED=f'b, sp, kept, litEnc, {ENCODERS}'
BEGUN='begin(b, d, litEnc, llCur, ofCur, mlCur, llPrev, ofPrev, mlPrev)'
CODED=lambda out,org: f'b.encode(postSplit, sp, kept, {out}, {org}, literals, sequences, len({org}), startReps, o.noEntropy, !o.allLitEntropy, litEnc, dictLitEnc, {ENCODERS})'
ACUTS=[('e.o.','o.',ALONE),('func (e *Encoder) encodeAll','func encodeAll',ALONE),
('encodeAll(enc encoder, src, dst []byte) []byte {\n',f'encodeAll(o encoderOptions, d *dict, f *finder, {STATE}, src, dst []byte) (result []byte) {{\n',ALONE),
('encodeAllBlocks(enc encoder, src, dst []byte) []byte {\n',f'encodeAllBlocks(o encoderOptions, d *dict, f *finder, window int, {STATE}, src, dst []byte) (result []byte) {{\n',ALONE),
('	fh := frameHeader{\n		ContentSize:   uint64(len(src)),\n','	var id uint32\n	if d != nil {\n		id = d.id\n	}\n	fh := frameHeader{\n		ContentSize:   uint64(len(src)),\n',ALONE),
('o.dict.ID()','id',ALONE),('enc.WindowSize(','f.WindowSize(',ALONE),
('''	// If less than 1MB, allocate a buffer up front.
	if len(dst) == 0 && cap(dst) == 0 && len(src) < 1<<20 && !o.lowMem {
		dst = make([]byte, 0, len(src))
	}
''','''	window := int(fh.WindowSize)
	if single {
		window = len(src)
	}
''','a slice has no room behind its end in the model. Window is only for the contracts: what the header allows, which the match finder has to keep to'),
('''		enc.Reset(o.dict, true)
		// Slightly faster with no history and everything in one block.
		if o.crc {
			_, _ = enc.CRC().Write(src)
		}
		blk := enc.Block()
		blk.last = true
		if o.dict == nil {
			enc.EncodeNoHist(blk, src)
		} else {
			enc.Encode(blk, src)
		}

		// If we got the exact same number of literals as input,
		// assume the literals cannot be compressed.
		oldout := blk.output
		// Output directly to dst
		blk.output = dst

		err := blk.encode(src, o.noEntropy, !o.allLitEntropy)
		if err != nil {
			panic(err)
		}
		dst = blk.output
		blk.output = oldout
''',f'		dst = encodeOne(o, d, f, window, {HANDED}, src, dst)\n','what encodeAll does with an input that fits in one block is a function of its own. '+FINDER),
('e.encodeAllBlocks(enc, src, dst)',f'encodeAllBlocks(o, d, f, window, {HANDED}, src, dst)',ALONE),('enc.AppendCRC(dst)','appendCRC(dst, src)',SUMMED),('skippableFrame(dst, add, rand.Reader)','skippableFrame(dst, add)',ANYTHING),
# encodeAllBlocks
('''	enc.Reset(o.dict, false)
	if o.dict == nil && len(src) < maxInPlaceLen-3*o.windowSize {
		enc.inPlace(src[:0])
		defer enc.inPlace(nil)
	}
	blk := enc.Block()
''',f'	dictLitEnc := {BEGUN}\n	result = slices.Clone(dst)\n	rest := slices.Clone(src)\n',FINDER+'. '+MEMORY),
('	for len(src) > 0 {\n		todo := src\n','	for len(rest) > 0 {\n		todo := slices.Clone(rest)\n',MEMORY),('			todo = todo[:o.blockSize]\n','			todo = slices.Clone(rest[:o.blockSize])\n',MEMORY),
('''		src = src[len(todo):]
		if o.crc {
			_, _ = enc.CRC().Write(todo)
		}
		blk.pushOffsets()
		enc.Encode(blk, todo)
		if len(src) == 0 {
			blk.last = true
		}
		err := blk.encode(todo, o.noEntropy, !o.allLitEntropy)
''',f'		rest = rest[len(todo):]\n		{FINDING("slices.Clone(result[len(dst):])","todo")}		if len(rest) == 0 {{\n			b.last = true\n		}}\n		var output []byte\n		output, _, err := {CODED("output","todo")}\n',FINDER+'. '+SUMMED),
('		dst = append(dst, blk.output...)\n		blk.reset(nil)\n	}\n	return dst\n','		result = append(result, output...)\n		b.last = false\n		dictLitEnc = nil\n	}\n	return result\n',ALONE),
# the header, the checksum and the padding
('append(dst, frameMagic...)','append(dst, 0x28, 0xb5, 0x2f, 0xfd)','go2lean does not append a string: the four bytes of frameMagic are written out'),
('		var tmp [4]byte\n','',MEMORY),('			tmp[0] = uint8(f.DictID)\n			dictIDContent = tmp[:1]\n','			dictIDContent = []byte{uint8(f.DictID)}\n',MEMORY),
('			binary.LittleEndian.PutUint16(tmp[:2], uint16(f.DictID))\n			dictIDContent = tmp[:2]\n','			dictIDContent = []byte{uint8(f.DictID), uint8(f.DictID >> 8)}\n',MEMORY),
('			binary.LittleEndian.PutUint32(tmp[:4], f.DictID)\n			dictIDContent = tmp[:4]\n','			dictIDContent = []byte{uint8(f.DictID), uint8(f.DictID >> 8), uint8(f.DictID >> 16), uint8(f.DictID >> 24)}\n',MEMORY),
('func (e *fastBase) AppendCRC(','func appendCRC(',ALONE),('func appendCRC(dst []byte) []byte {\n	crc := e.crc.Sum(e.tmp[:0])\n','func appendCRC(dst, src []byte) []byte {\n	crc := hashed(src)\n',SUMMED),
('func (e *fastBase) WindowSize(','func (f *finder) WindowSize(',ALONE),('e.maxMatchOff','f.maxMatchOff',ALONE),
('skippableFrame(dst []byte, total int, r io.Reader) ([]byte, error) {\n','skippableFrame(dst []byte, total int) (result []byte, err error) {\n',ANYTHING),
('fmt.Errorf("requested skippable frame (%d) < 8", total)','errSkip','the text of an error is not in the model'),('fmt.Errorf("requested skippable frame (%d) > max uint32", total)','errSkip','the text of an error is not in the model'),
('	dst = append(dst, 0x50, 0x2a, 0x4d, 0x18)\n','	result = slices.Clone(dst)\n	result = append(result, 0x50, 0x2a, 0x4d, 0x18)\n',MEMORY),('	dst = append(dst, uint8(f), uint8(f>>8), uint8(f>>16), uint8(f>>24))\n','	result = append(result, uint8(f), uint8(f>>8), uint8(f>>16), uint8(f>>24))\n',MEMORY),
('	start := len(dst)\n	dst = append(dst, make([]byte, f)...)\n	_, err := io.ReadFull(r, dst[start:])\n	return dst, err\n','	result = append(result, random(int(f))...)\n	return result, nil\n',ANYTHING),
# the tables of a dictionary
('	seed := func(dst, src *fseEncoder) {\n','func seed(t int, dst, src *fseEncoder) {\n','a function inside seedPrevFromDict is a function of its own. T says for which part it is, for the contract'),
('		ct := dst.ct\n','',MEMORY),('		ct.stateTable = append(ct.stateTable[:0], src.ct.stateTable...)\n','		dst.ct.stateTable = slices.Clone(src.ct.stateTable)\n',MEMORY),
('''		if cap(ct.symbolTT) < len(src.ct.symbolTT) {
			ct.symbolTT = make([]symbolTransform, len(src.ct.symbolTT))
		}
		ct.symbolTT = ct.symbolTT[:len(src.ct.symbolTT)]
		copy(ct.symbolTT, src.ct.symbolTT[:src.symbolLen])
		dst.ct = ct
''','''		symbolTT := stale(len(src.ct.symbolTT))
		for i := range int(src.symbolLen) {
			symbolTT[i] = src.ct.symbolTT[i]
		}
		dst.ct.symbolTT = symbolTT
''',ANYTHING+'. A loop stands for copy')]
FILEC={
'func (e *Encoder) encodeAll(':'''requires f != nil && b != nil && sp != nil && kept != nil && able(kept.litPrev) && litEnc != nil && huffReady(*litEnc) && (d != nil ==> loaded(*d))
requires 0 < o.blockSize && o.blockSize <= 1<<17 && o.blockSize <= o.windowSize && o.windowSize == int(f.maxMatchOff) && wide(f.maxMatchOff) && 0 <= o.pad && o.pad <= 1<<30 && len(src) < 1<<40 && len(dst) < 1<<33
requires llCur != nil && llPrev != nil && llStd != nil && blank(*llCur) && previous(0, *llPrev) && standard(0, *llStd)
requires ofCur != nil && ofPrev != nil && ofStd != nil && blank(*ofCur) && previous(1, *ofPrev) && standard(1, *ofStd)
requires mlCur != nil && mlPrev != nil && mlStd != nil && blank(*mlCur) && previous(2, *mlPrev) && standard(2, *mlStd)
ensures f != nil && f.maxMatchOff == old(f).maxMatchOff && b != nil && sp != nil && kept != nil && able(kept.litPrev) && litEnc != nil && huffReady(*litEnc)
ensures llCur != nil && llPrev != nil && llStd != nil && blank(*llCur) && previous(0, *llPrev) && standard(0, *llStd)
ensures ofCur != nil && ofPrev != nil && ofStd != nil && blank(*ofCur) && previous(1, *ofPrev) && standard(1, *ofStd)
ensures mlCur != nil && mlPrev != nil && mlStd != nil && blank(*mlCur) && previous(2, *mlPrev) && standard(2, *mlStd)
ensures sameDict(old(d), d) && eq(old(src), src)
ensures len(src) == 0 && !o.fullZero ==> eq(result, old(dst))
ensures len(src) == 0 && o.fullZero ==> nothing(old(dst), result)
ensures len(src) > 0 ==> written(o, old(d), old(src), old(dst), result) && (o.pad > 0 ==> len(result)%o.pad == 0)''',
'func (e *Encoder) encodeAllBlocks(':'''requires f != nil && b != nil && sp != nil && kept != nil && able(kept.litPrev) && litEnc != nil && huffReady(*litEnc) && (d != nil ==> loaded(*d))
requires 0 < o.blockSize && o.blockSize <= 1<<17 && 0 < len(src) && len(src) < 1<<40 && len(dst) < 1<<42 && (window >= len(src) || window >= o.blockSize)
requires llCur != nil && llPrev != nil && llStd != nil && blank(*llCur) && previous(0, *llPrev) && standard(0, *llStd)
requires ofCur != nil && ofPrev != nil && ofStd != nil && blank(*ofCur) && previous(1, *ofPrev) && standard(1, *ofStd)
requires mlCur != nil && mlPrev != nil && mlStd != nil && blank(*mlCur) && previous(2, *mlPrev) && standard(2, *mlStd)
ensures f != nil && f.maxMatchOff == old(f).maxMatchOff && b != nil && sp != nil && kept != nil && able(kept.litPrev) && litEnc != nil && huffReady(*litEnc) && sameDict(old(d), d) && eq(old(src), src) && blocks(d, window, src, old(dst), result) && len(result) <= len(old(dst))+4*len(src)
ensures llCur != nil && llPrev != nil && llStd != nil && blank(*llCur) && previous(0, *llPrev) && standard(0, *llStd)
ensures ofCur != nil && ofPrev != nil && ofStd != nil && blank(*ofCur) && previous(1, *ofPrev) && standard(1, *ofStd)
ensures mlCur != nil && mlPrev != nil && mlStd != nil && blank(*mlCur) && previous(2, *mlPrev) && standard(2, *mlStd)''',
'func (f frameHeader) appendTo(':'''requires (!f.SingleSegment ==> windowed(f.WindowSize)) && len(dst) < 1<<46
ensures framed(old(f), old(dst), result) && len(result) <= len(old(dst)) + 18''',
'func (e *fastBase) WindowSize(':'''requires f != nil && wide(f.maxMatchOff) && 0 < size
ensures f != nil && spans(old(f).maxMatchOff, size, result) && f.maxMatchOff == old(f).maxMatchOff''',
'func (e *fastBase) AppendCRC(':'''requires len(dst) < 1<<46
ensures joined(old(dst), result, src) && len(result) == len(old(dst))+4''',
'func calcSkippableFrame(':'''requires 0 <= written && 0 < wantMultiple && written < 1<<46 && wantMultiple <= 1<<30
ensures (result == 0 || 8 <= result) && result < 1<<30+8 && (written+int64(result))%wantMultiple == 0''',
'func skippableFrame(':'''requires (total == 0 || 8 <= total) && total < 1<<31 && len(dst) < 1<<46
ensures err == nil && skipped(old(dst), result) && len(result) == len(old(dst))+total'''}
ONEC='''requires f != nil && b != nil && sp != nil && kept != nil && able(kept.litPrev) && litEnc != nil && huffReady(*litEnc) && (d != nil ==> loaded(*d))
requires len(src) <= o.blockSize && 0 < o.blockSize && o.blockSize <= 1<<17 && 0 < len(src) && len(src) < 1<<40 && len(dst) < 1<<34 && (window >= len(src) || window >= o.blockSize)
requires llCur != nil && llPrev != nil && llStd != nil && blank(*llCur) && previous(0, *llPrev) && standard(0, *llStd)
requires ofCur != nil && ofPrev != nil && ofStd != nil && blank(*ofCur) && previous(1, *ofPrev) && standard(1, *ofStd)
requires mlCur != nil && mlPrev != nil && mlStd != nil && blank(*mlCur) && previous(2, *mlPrev) && standard(2, *mlStd)
ensures f != nil && f.maxMatchOff == old(f).maxMatchOff && b != nil && sp != nil && kept != nil && able(kept.litPrev) && litEnc != nil && huffReady(*litEnc) && sameDict(old(d), d) && eq(old(src), src) && blocks(d, window, src, old(dst), result) && len(result) <= len(old(dst))+4*len(src)
ensures llCur != nil && llPrev != nil && llStd != nil && blank(*llCur) && previous(0, *llPrev) && standard(0, *llStd)
ensures ofCur != nil && ofPrev != nil && ofStd != nil && blank(*ofCur) && previous(1, *ofPrev) && standard(1, *ofStd)
ensures mlCur != nil && mlPrev != nil && mlStd != nil && blank(*mlCur) && previous(2, *mlPrev) && standard(2, *mlStd)'''
BEGINC='''requires b != nil && litEnc != nil && huffReady(*litEnc) && (d != nil ==> loaded(*d))
requires llCur != nil && llPrev != nil && blank(*llCur) && previous(0, *llPrev)
requires ofCur != nil && ofPrev != nil && blank(*ofCur) && previous(1, *ofPrev)
requires mlCur != nil && mlPrev != nil && blank(*mlCur) && previous(2, *mlPrev)
ensures b != nil && b.last == false && litEnc != nil && huffReady(*litEnc) && (dictLitEnc != nil ==> huffReady(*dictLitEnc)) && waits(*litEnc, dictLitEnc, false) && begun(d, *litEnc, dictLitEnc, *llPrev, *ofPrev, *mlPrev)
ensures llCur != nil && llPrev != nil && blank(*llCur) && previous(0, *llPrev)
ensures ofCur != nil && ofPrev != nil && blank(*ofCur) && previous(1, *ofPrev)
ensures mlCur != nil && mlPrev != nil && blank(*mlCur) && previous(2, *mlPrev)'''
SEEDC='''requires dst != nil && previous(t, *dst) && 0 <= t && t <= 2 && (src != nil ==> len(src.norm) == 256 && good(t, *src))
requires src == nil ==> dst.symbolLen == 0
ensures dst != nil && previous(t, *dst) && seeded(*dst, src)'''
ALOOPS=[('	for len(rest) > 0 {','''invariant f != nil && f.maxMatchOff == old(f).maxMatchOff && b != nil && sp != nil && kept != nil && able(kept.litPrev) && litEnc != nil && huffReady(*litEnc) && b.last == false && sameDict(old(d), d) && eq(old(src), src)
invariant (dictLitEnc != nil ==> huffReady(*dictLitEnc)) && waits(*litEnc, dictLitEnc, false) && len(rest) <= len(src)
invariant len(old(dst)) <= len(result) && len(result) <= len(old(dst))+4*(len(src)-len(rest))
invariant between(d, window, src, rest, old(dst), result, *litEnc, dictLitEnc, *llPrev, *ofPrev, *mlPrev)
invariant llCur != nil && llPrev != nil && llStd != nil && blank(*llCur) && previous(0, *llPrev) && standard(0, *llStd)
invariant ofCur != nil && ofPrev != nil && ofStd != nil && blank(*ofCur) && previous(1, *ofPrev) && standard(1, *ofStd)
invariant mlCur != nil && mlPrev != nil && mlStd != nil && blank(*mlCur) && previous(2, *mlPrev) && standard(2, *mlStd)
decreases len(rest)'''),
('	for toAdd < skippableFrameHeader {','''invariant 0 < toAdd && toAdd < 1<<30+8 && (written+toAdd)%wantMultiple == 0
decreases 8 - toAdd'''),
('		for i := range int(src.symbolLen) {','''invariant len(symbolTT) == len(src.ct.symbolTT) && taken(src.ct.symbolTT, symbolTT, i)''')]
FP=Package('encgo','zstd',['encoder.go','enc_base.go','frameenc.go','framedec.go','seqenc.go','dict.go','encoder_options.go'],ACUTS,ALOOPS,FILEC)
if FP.const('frameMagic').split('= ')[-1].strip()!=r'"\x28\xb5\x2f\xfd"': die('zstd: frameMagic is not what the model writes')
RESETS=[m.group(0) for _,s in FP.all for m in re.finditer(r'^func \(e \*\w+\) Reset\(d \*dict, singleBlock bool\) \{\n(?:.*\n)*?\}\n',s,re.M)]
if len(RESETS)!=8 or any(len(re.findall(r'^\te\.(?:resetBase|fastEncoder\.Reset)\(d, singleBlock\)$',r,re.M))!=1 for r in RESETS): die("zstd has a new match finder, or one whose Reset does not call resetBase, or fastEncoder's Reset, once. The proofs take resetBase for what each Reset does to the block and its encoders.")
if [l.strip() for r in RESETS for l in r.split('\n') if re.search(r'\bblk\b',l)]!=['e.blk.dictMargin = 8','e.blk.dictMargin = 16','e.blk.dictMargin = 32']: die('zstd: the Reset of a match finder does something else to the block than to set dictMargin. The proofs take resetBase for what each Reset does to the block and its encoders.')
OWN_METHODS=[m for f in sorted(os.listdir(os.path.join(ROOT,'zstd'))) if f.endswith('.go') and not f.endswith('_test.go') for m in re.findall(r'^func \(\w+ (\*\w+)\) (WindowSize|CRC|AppendCRC|Block)\(',open(os.path.join(ROOT,'zstd',f)).read(),re.M)]
if sorted(OWN_METHODS)!=[('*fastBase','AppendCRC'),('*fastBase','Block'),('*fastBase','CRC'),('*fastBase','WindowSize'),('*ultraEncoder','WindowSize')]: die(f'zstd: a match finder has a WindowSize, CRC, AppendCRC or Block of its own, which the proofs do not see: {OWN_METHODS}')
if not re.search(r'^\tMaxWindowSize = 1 << 29$',open(os.path.join(ROOT,'zstd/framedec.go')).read(),re.M) or not re.search(r'^\tmaxCompressedBlockSize = 128 << 10$',open(os.path.join(ROOT,'zstd/blockdec.go')).read(),re.M): die('zstd: the limits of the window or of a block have changed, which encodeAll needs')
SEEDS=FP.fn('func (s *seqCoders) seedPrevFromDict(').split('	seed(s.')
if [x.strip() for x in SEEDS[1:]]!=['llPrev, d.llEnc)','mlPrev, d.mlEnc)','ofPrev, d.ofEnc)\n}'] or 'seedPrevFromDict(d *dict) {\nfunc seed(' not in SEEDS[0]: die('zstd: seedPrevFromDict no longer calls seed for each of its three encoders, and does no more')
FP.write('file.go','import (\n\t"errors"\n\t"math"\n\t"math/bits"\n\t"slices"\n)\n','const (\n'+FP.const('MinWindowSize')+'\n)\n',FP.line('const skippableFrameHeader')+'\n','var errSkip = errors.New("requested skippable frame has a wrong size")\n',FP.decl('type frameHeader struct'),
 '// dict has the fields of zstd\'s dict that the encoder reads.\ntype dict struct {\n'+FP.fields('dict',['id','litEnc','llEnc, ofEnc, mlEnc','offsets','content']).replace('huff0.','huff0')+'\n}\n',
 '// encoderOptions has the fields of zstd\'s encoderOptions that encodeAll reads.\ntype encoderOptions struct {\n'+FP.fields('encoderOptions',['single','pad','blockSize','windowSize','crc','fullZero','noEntropy','allLitEntropy'])+'\n}\n',
 lean(SEEDC)+SEEDS[0][SEEDS[0].index('func seed('):],
 '// begin is what resetBase does to a block and its encoders, with reset, initNewEncode and seedPrevFromDict, which it calls.\n//\n'+lean(BEGINC)+'func begin(b *blockEnc, d *dict, litEnc *huff0Scratch, llCur, ofCur, mlCur, llPrev, ofPrev, mlPrev *fseEncoder) (dictLitEnc *huff0Scratch) {\n\tb.last = false\n\tlitEnc.Reuse = huff0ReusePolicyNone\n\tcompareSwap(compModePredefined, llCur, llPrev)\n\tcompareSwap(compModePredefined, mlCur, mlPrev)\n\tcompareSwap(compModePredefined, ofCur, ofPrev)\n\tif d == nil {\n\t\treturn nil\n\t}\n\tseed(0, llPrev, d.llEnc)\n\tseed(2, mlPrev, d.mlEnc)\n\tseed(1, ofPrev, d.ofEnc)\n\treturn unused(d.litEnc, false)\n}\n',
 '// encodeOne is what encodeAll does with an input that fits in one block.\n//\n'+lean(ONEC)+f'func encodeOne(o encoderOptions, d *dict, f *finder, window int, {STATE}, src, dst []byte) (result []byte) {{\n\tdictLitEnc := {BEGUN}\n\tb.last = true\n\t{FINDING("nil","src")}\tvar err error\n\tresult, _, err = {CODED("dst","src")}\n\tif err != nil {{\n\t\tpanic(err)\n\t}}\n\treturn result\n}}\n',
 *map(FP.fn,FILEC))
FP.done()
# loadDict, which makes an encoder's dictionary from its bytes.
READER='go2lean has no function that uses the variables around it: readDec is a function of its own, with the reader as a parameter'
TEXTS='the numbers in the text of an error, and the variable for a wrong magic number, are not in the model'
SIDE='the tables that only a decoder uses are left out: the three descriptions are read into variables'
DICTCUTS=[('*fseDecoder','*decoded',SIDE),
('''	d := dict{
		llDec: sequenceDec{fse: &fseDecoder{}},
		ofDec: sequenceDec{fse: &fseDecoder{}},
		mlDec: sequenceDec{fse: &fseDecoder{}},
	}
''','	llDec, ofDec, mlDec := &decoded{}, &decoded{}, &decoded{}\n	d := dict{}\n',SIDE),
('d.llDec.fse','llDec',SIDE),('d.ofDec.fse','ofDec',SIDE),('d.mlDec.fse','mlDec',SIDE),('return nil, ErrMagicMismatch\n','return nil, errors.New("magic number mismatch")\n',TEXTS),
('fmt.Errorf("initial offset bigger than dictionary content size %d, offsets: %v", len(d.content), d.offsets)','errors.New("initial offset bigger than dictionary content size")',TEXTS),
('huff0.','huff0','the functions of huff0 are stand-ins in helpers.go'),('		b:   b,\n','		b:   slices.Clone(b),\n',MEMORY),
('readDec(table','readDec(&br, table',READER),('readNCount(&br, i)','readNCount(br, i)',READER),
('		if debugDecoder || debugEncoder {\n			println("Read table ok", "symbolLen:", dec.symbolLen)\n		}\n		// Set decoders as predefined so they aren\'t reused.\n		dec.preDefined = true\n','','the debug output is left out. '+SIDE),
('	var e fseEncoder\n','	e := &fseEncoder{}\n','go2lean wants a pointer for the calls'),('	return &e\n','	return e\n','go2lean wants a pointer for the calls'),
('	e.setBits(bitTables[t])\n','	if t == tableLiteralLengths {\n		e.setBits(slices.Clone(llBitsTable[:]))\n	} else if t == tableMatchLengths {\n		e.setBits(slices.Clone(mlBitsTable[:]))\n	} else {\n		e.setBits(nil)\n	}\n','go2lean has no array of slices: the three entries of bitTables are written out'),
(') *fseEncoder {\n',') (result *fseEncoder) {\n','a name for the contract')]
DICTC={'func (b *byteReader) advance(':'''requires b != nil && inside(*b) && n <= 1<<20 && len(b.b) < 1<<62
ensures b != nil && ahead(old(b.off), b.off, n) && eq(old(b).b, b.b)''',
'func (b *byteReader) overread(':'''requires b != nil
ensures b != nil && result == (b.off > len(b.b)) && b.off == old(b.off) && eq(old(b).b, b.b)''',
'func (b byteReader) Uint32(':'''requires inside(b)
ensures 4 <= len(b.b)-b.off ==> word(b.b, b.off, result)''',
'func (b byteReader) unread(':'''requires inside(b)
ensures unseen(b, result)''',
'func (b byteReader) remain(':'''requires inside(b)
ensures result == len(b.b)-b.off''',
'func newDictSeqEncoder(':'''requires t <= 2 && (src != nil && src.symbolLen != 0 ==> probable(t, *src))
ensures src == nil || src.symbolLen == 0 ==> result == nil
ensures src != nil && src.symbolLen != 0 ==> result != nil && suited(t, *result) && carried(*src, *result)''',
'func loadDict(':'''requires len(b) < 1<<48
ensures result1 == nil ==> result0 != nil && loaded(*result0) && dictionary(b, *result0)'''}
READC='''requires br != nil && dec != nil && len(dec.norm) == 256 && inside(*br) && len(br.b) < 1<<62 && i <= 2
ensures result == nil ==> br != nil && dec != nil && eq(old(br).b, br.b)
ensures result == nil ==> len(dec.norm) == 256 && inside(*br) && old(br.off) <= br.off && probable(i, *dec) && got(old(br).b, old(br.off), *dec, br.off)'''
DP=Package('encgo','zstd',['dict.go','seqenc.go','bytereader.go','fse_predefined.go'],DICTCUTS,[('		for i := 1; i <= r; i++ {','invariant 1 <= i && i <= r+1\ndecreases r + 1 - i')],DICTC)
whole=DP.fn('func loadDict('); a=whole.index('	readDec := func(i tableIndex, dec *decoded) error {\n'); z=whole.index('\n	}\n\n',a)+4
DP.write('load.go','import (\n\t"encoding/binary"\n\t"errors"\n\t"fmt"\n\t"io"\n\t"slices"\n)\n',DP.line('const dictMagic = ')+'\n',DP.line('type tableIndex ')+'\n','const (\n'+'\n'.join(map(DP.const,('tableLiteralLengths','tableOffsets','tableMatchLengths')))+'\n)\n',DP.decl('type byteReader struct'),
 *map(DP.fn,[x for x in DICTC if x!='func loadDict(']),
 '// readDec is the function of that name inside loadDict.\n//\n'+lean(READC)+whole[a:z].replace('	readDec := func(','func readDec(br *byteReader, ',1),whole[:a]+whole[z+1:])
if not re.search(r'^\tbitTables = \[3\]\[\]byte\{tableLiteralLengths: llBitsTable\[:\], tableOffsets: nil, tableMatchLengths: mlBitsTable\[:\]\}$',open(os.path.join(ROOT,'zstd/fse_predefined.go')).read(),re.M): die('zstd: bitTables is not what the model of newDictSeqEncoder writes out')
if not re.search(r'^\ttableLogDefault = 11$',open(os.path.join(ROOT,'huff0/huff0.go')).read(),re.M): die('huff0: tableLogDefault is not the 11 that TCB/Call/Dict.lean has for a new Scratch')
DP.done()
# What a new encoder starts with: the tables of initPredefined and what blockEnc.init makes.
ONCE='go2lean has no sync.Once and no variables of a package that change: each table that initPredefined makes is the result of a function'
NEWCUTS=[('			enc := &fsePredefEnc[i]\n','			enc := &fseEncoder{}\n',ONCE),('copy(enc.norm[:], f.norm[:])','enc.norm = f.norm','go2lean has no two parts of arrays in one copy: both arrays have 256 numbers, so this is the same'),('				panic(fmt.Errorf("building encoding table %v: %v", tableIndex(i), err))\n','				panic("building encoding table")\n',TEXTS),
('			enc.setBits(bitTables[i])\n','			if i == tableLiteralLengths {\n				enc.setBits(slices.Clone(llBitsTable[:]))\n			} else if i == tableMatchLengths {\n				enc.setBits(slices.Clone(mlBitsTable[:]))\n			} else {\n				enc.setBits(nil)\n			}\n','go2lean has no array of slices: the three entries of bitTables are written out'),
('b.litEnc','litEnc',HAND),('huff0.','huff0','the Scratch of huff0 is huff0Scratch'),*((f'b.coders.{p}{a}',f'{p}{c}',HAND) for p in ('ll','of','ml') for a,c in (('Enc','Cur'),('Prev','Prev')))]
NP=Package('encgo','zstd',['fse_predefined.go','blockenc.go'],NEWCUTS,[],{})
MADE='f != nil && 0 < o.blockSize && o.blockSize <= 1<<17 && o.blockSize <= o.windowSize && o.windowSize == int(f.maxMatchOff) && wide(f.maxMatchOff) && 0 <= o.pad && o.pad <= 1<<30 && len(src) < 1<<40 && len(dst) < 1<<33 && (d != nil ==> loaded(*d))'
NP.write('new.go','import (\n\t"slices"\n)\n',
 '// predefProbs is what initPredefined writes to the decoding table, before it makes both tables from it.\n//\n'+lean('requires i <= 2\nensures result != nil && result.symbolLen != 0 && probable(i, *result) && usual(i, *result)')+'func predefProbs(i tableIndex) (result *decoded) {\n	f := new(decoded)\n'+NP.piece('			switch tableIndex(i) {\n','			if err := f.buildDtable(')+'	return f\n}\n',
 '// predefinedEnc is what initPredefined does for an entry of fsePredefEnc.\n//\n'+lean('requires i <= 2\nensures result != nil && builtin(i, *result)')+'func predefinedEnc(i tableIndex) (result *fseEncoder) {\n	f := predefProbs(i)\n'+NP.piece('			enc := &fsePredefEnc[i]\n','		}\n	})\n}')+'	return enc\n}\n',
 '// newCoders is what blockEnc.init makes for a new block.\n//\n'+lean('ensures litEnc != nil && huffReady(*litEnc)\n'+'\n'.join(f'ensures {p}Cur != nil && {p}Prev != nil && blank(*{p}Cur) && previous({i}, *{p}Prev)' for i,p in enumerate(PARTS)))+f'func newCoders() (litEnc *huff0Scratch, {ENCODERS.split(", llStd")[0]} *fseEncoder) {{\n'+NP.piece('	if b.coders.mlEnc == nil {\n','	b.reset(nil)\n}\n\n// initNewEncode')+f'	return litEnc, {ENCODERS.split(", llStd")[0]}\n}}\n',
 '// encodeNew is encodeAll with an encoder that has written nothing yet. Reset has then just called blockEnc.init, and encode makes a new blockSplit.\n//\n'+lean(f'requires b != nil && {MADE}\nensures len(src) == 0 && !o.fullZero ==> eq(result, old(dst))\nensures len(src) == 0 && o.fullZero ==> nothing(old(dst), result)\nensures len(src) > 0 ==> written(o, old(d), old(src), old(dst), result) && (o.pad > 0 ==> len(result)%o.pad == 0)')+
 f'func encodeNew(o encoderOptions, d *dict, f *finder, b *blockEnc, src, dst []byte) (result []byte) {{\n	litEnc, {ENCODERS.split(", llStd")[0]} := newCoders()\n	llStd, ofStd, mlStd := predefinedEnc(0), predefinedEnc(1), predefinedEnc(2)\n	sp, kept := &blockSplit{{}}, &splitSaved{{}}\n	return encodeAll(o, d, f, b, sp, kept, litEnc, {ENCODERS}, src, dst)\n}}\n')
# The model takes the tables of initPredefined as made, and as they were.
for f,t in NP.all:
    for l in t.split('\n'):
        if 'fsePredefEnc' in (c:=re.sub(r'//.*','',l)) and not re.search(r'\.chooseComp\([^&]*(?:&sp\.\w+[^&]*)?&fsePredefEnc\[\w+\], [^&]*$',c) and l not in ('\tfsePredefEnc [3]fseEncoder','\t\t\tenc := &fsePredefEnc[i]','\tofTT, mlTT := fsePredefEnc[tableOffsets].ct.symbolTT[ofc], fsePredefEnc[tableMatchLengths].ct.symbolTT[mlc]'): die(f'zstd/{f} uses fsePredefEnc in a new way, and the proofs take its tables as initPredefined made them:\n'+l.strip())
if 'func NewWriter(w io.Writer, opts ...EOption) (*Encoder, error) {\n\tinitPredefined()\n' not in dict(NP.all)['encoder.go']: die('zstd: NewWriter does not begin with initPredefined, which makes the tables that the proofs take an encoder to have')
NP.done()
E.write('ctable.go','import (\n\t"errors"\n\t"fmt"\n\t"math/bits"\n)\n',*(E.decl(f'type {t} struct') for t in ('fseEncoder','cTable')),*map(E.fn,[x for x in ECONTRACTS if x not in COUNTED+CHOSEN+GENERATED+WRITES+HEADERS+HUFFED+BLOCKS]))
E.write('counts.go','import (\n\t"errors"\n\t"slices"\n)\n','const (\n'+E.const('minEncTablelog')+'\n)\n',E.find(r'^var rtbTable = .*$','rtbTable').group(0)+'\n',*map(E.fn,COUNTED))
E.write('choose.go','import (\n\t"math"\n\t"math/bits"\n\t"slices"\n)\n','type blockEnc struct {\n	highRatio, ultra bool\n'+E.fields('blockEnc',['last','dictMargin','seqMargin'])+'\n}\n',E.line('type seqCompMode')+'\n',
 E.find(r'^const \(\n\tcompModePredefined seqCompMode(?:.*\n)*?\)$','compModePredefined').group(0)+'\n','const (\n'+E.const('maxEncTableLog')+'\n)\n',*map(E.fn,CHOSEN))
E.write('codes.go','import (\n\t"math"\n\t"math/bits"\n)\n','const (\n'+'\n'.join(map(E.const,('maxLiteralLengthSymbol','maxOffsetBits','maxMatchLengthSymbol')))+'\n)\n',*(E.find(rf'^var {v} = (?:.*\n)*?.*\}}$',v).group(0)+'\n' for v in ('llCodeTable','mlCodeTable')),*map(E.fn,GENERATED))
E.write('bits.go','import "slices"\n',E.decl('type bitWriter struct'),E.decl('type cState struct'),*(E.find(rf'^var {v} = (?:.*\n)*?.*\}}.*$',v).group(0)+'\n' for v in ('bitMask16','bitMask32')),*map(E.fn,WRITES))
E.write('header.go','import (\n\t"math"\n\t"math/bits"\n)\n',*(E.line(f'type {t} ')+'\n' for t in ('blockType','literalsBlockType','blockHeader','literalsHeader')),*map(E.fn,HEADERS))
E.done()

# fse's Decompress, which decodes the weights of a Huffman table for huff0.
ALIAS='go2lean has no two names for the same memory'
FCUTS=[
('func (s *Scratch) readNCount() error {\n','func (s *Scratch) readNCount(b *byteReader) error {\n',ALIAS+': the reader is a parameter, not a field of the Scratch'),
('		b         = &s.br\n','',ALIAS+': the reader is a parameter, not a field of the Scratch'),
('	s.allocDtable()\n	symbolNext := s.ct.stateTable[:256]\n','	s.decTable = make([]decSymbol, 1<<s.actualTableLog)\n	symbolNext := make([]uint16, 256)\n','the table and the scratch memory are new, where fse can use old memory: what it holds makes no difference to the proof'),
('		for i, v := range s.norm[:s.symbolLen] {\n','		norm := head(s.norm, s.symbolLen)\n		for i, v := range norm {\n','go2lean has no range over a part of an array: the loop goes over a copy'),
('		for ss, v := range s.norm[:s.symbolLen] {\n','		norm := head(s.norm, s.symbolLen)\n		for ss, v := range norm {\n','go2lean has no range over a part of an array: the loop goes over a copy'),
('		for u, v := range s.decTable {\n			symbol := v.symbol\n','		for u := range s.decTable {\n			symbol := s.decTable[u].symbol\n','go2lean has no range over what the loop writes to: it reads the entry by its index'),
('	br := &s.bits\n	if err := br.init(s.br.unread()); err != nil {\n','	br := new(bitReader)\n	if err := br.init(in); err != nil {\n',ALIAS+': the bit reader is a variable, not a field, and the stream is a parameter'),
('func (s *Scratch) decompress() error {\n','func (s *Scratch) decompress(in []byte) error {\n',ALIAS+': the bit reader is a variable, not a field, and the stream is a parameter'),
('	var tmp = s.ct.tableSymbol[:256]\n','	tmp := make([]byte, 256)\n','the table and the scratch memory are new, where fse can use old memory: what it holds makes no difference to the proof'),
('	br    *bitReader\n	dt    []decSymbol\n','',ALIAS+': the two decoders get the reader and the table as parameters'),
('	d.dt = dt\n	d.br = in\n','',ALIAS+': the two decoders get the reader and the table as parameters'),
('	in       []byte\n','	in       []byte //lean:reads\n',MEM),('	b   []byte\n','	b   []byte //lean:reads\n',MEM),
('	b.value = binary.LittleEndian.Uint64(b.in[b.off-8:])\n','	b.value = load64(b.in, b.off-8)\n','the load is load64, which is trusted, as in the other readers'),
]
END='an invariant of go2lean holds at a break too, so the loop returns what stands behind it'
FCUTS+=[(f'			s.Out = append(s.Out, {a}.final(), {b}.final())\n			break\n',f'			s.Out = append(s.Out, {a}.final(s.decTable), {b}.final(s.decTable))\n			return br.close()\n',END) for a,b in (('s1','s2'),('s2','s1'))]+[('	}\n	return br.close()\n}\n','	}\n}\n',END)]
FCUTS+=[
('	s, err := s.prepare(b)\n	if err != nil {\n		return nil, err\n	}\n	defer s.cleanup()\n','	br := new(byteReader)\n	br.init(b)\n','prepare is one line: the reader gets b. What else it does is for the size of the output and for encoding, and it can only complain of a TableLog above 12, where huff0 sets none or 6'),
('	err = s.readNCount()\n','	err := s.readNCount(br)\n',ALIAS+': the reader is a parameter, not a field of the Scratch'),
('	err = s.decompress()\n','	err = s.decompress(unread(*br, b))\n','the bit reader gets its part of b, and not of br.b, which is the same memory'),
]
PASS=ALIAS+': the two decoders get the reader and the table as parameters'
for d in ('s1','s2'):
    FCUTS+=[(f'{d}.init(br, s.decTable, ',f'{d}.init(br, ',PASS)]
    FCUTS+=[(f'		s.Out = append(s.Out, {d}.next())\n',f'		sym := {d}.next(br, s.decTable)\n		s.Out = append(s.Out, sym)\n','a call that changes the reader is a statement of its own: go2lean does not say which part of a statement is first')] if d=='s1' else [(f'		s.Out = append(s.Out, {d}.next())\n',f'		sym = {d}.next(br, s.decTable)\n		s.Out = append(s.Out, sym)\n','a call that changes the reader is a statement of its own: go2lean does not say which part of a statement is first')]
    FCUTS+=[(f'{d}.{m}()',f'{d}.{m}({a})',PASS) for m,a in dict(next='br, s.decTable',nextFast='br, s.decTable',finished='br, s.decTable',final='s.decTable').items()]
FCUTS+=[
('func (d *decoder) init(in *bitReader, dt []decSymbol, tableLog uint8) {\n','func (d *decoder) init(br *bitReader, tableLog uint8) {\n',PASS),
('	d.state = in.getBits(tableLog)\n','	d.state = br.getBits(tableLog)\n','go2lean cannot name the result of a parameter with the name in, which is a word of Lean'),
('func (d *decoder) next() uint8 {\n	n := &d.dt[d.state]\n	lowBits := d.br.getBits','func (d *decoder) next(br *bitReader, dt []decSymbol) uint8 {\n	n := dt[d.state]\n	lowBits := br.getBits',PASS),
('func (d *decoder) nextFast() uint8 {\n	n := d.dt[d.state]\n	lowBits := d.br.getBitsFast','func (d *decoder) nextFast(br *bitReader, dt []decSymbol) uint8 {\n	n := dt[d.state]\n	lowBits := br.getBitsFast',PASS),
('func (d *decoder) finished() bool {\n	return d.br.finished() && d.dt[','func (d *decoder) finished(br *bitReader, dt []decSymbol) bool {\n	return br.finished() && dt[',PASS),
('func (d *decoder) final() uint8 {\n	return d.dt[','func (d *decoder) final(dt []decSymbol) uint8 {\n	return dt[',PASS),
]
MAIN='invariant s != nil && br != nil && unchanged(*old(s), *s) && len(tmp) == 256 && turning(*old(s), in, tmp, off, s1, s2, *br)\ndecreases 256 - int(off)'
FR4='b != nil && 0 <= b.off && len(b.b)-b.off >= 4 && len(b.b) <= 127'
def held(n,prev='previous0'): return f'eq(old(b).b, b.b) && held(old(b).b, old(b.off), *s, charnum, {n}, gotTotal, remaining, {prev}, b.off, bitCount)'
FLOOPS=[
('	for remaining > 1 {',f'''invariant s != nil && {FR4}
invariant 5 <= s.actualTableLog && s.actualTableLog <= 6 && len(s.norm) == 256 && apart(*old(s), *s)
invariant width(threshold, nbBits) && threshold <= remaining && remaining < 2*threshold
invariant 0 <= gotTotal && gotTotal+remaining <= 65
invariant int(charnum)+int(remaining) <= 320 || previous0 && int(charnum)+int(remaining) <= 321
invariant (bitCount <= 7 || len(b.b)-b.off == 4) && bitCount <= 7+64*uint(charnum)
invariant {held('charnum')}
invariant window(b.b, b.off, bitCount, bitStream)
decreases 1000 - int(charnum)'''),
('			for (bitStream & 0xFFFF) == 0xFFFF {',f'''invariant {FR4}
invariant charnum <= n0 && spins(charnum, n0, b.b, b.off, bitStream) && (bitCount <= 7 || len(b.b)-b.off <= 5)
invariant bitCount <= 7+48*uint(charnum)+16*uint(n0)
invariant {held('n0')}
invariant window(b.b, b.off, bitCount, bitStream)
decreases (len(b.b)-b.off)*4294967296 + int(bitStream)'''),
('			for (bitStream & 3) == 3 {',f'''invariant run(charnum, n0, bitCount, bitStream, b.b, b.off)
invariant {held('n0')}
invariant window(b.b, b.off, bitCount, bitStream)
decreases bitStream'''),
('			for charnum < n0 {',f'''invariant s != nil && 5 <= s.actualTableLog && s.actualTableLog <= 6 && charnum <= n0 && len(s.norm) == 256 && apart(*old(s), *s)
invariant {held('n0','false')}
decreases int(n0) - int(charnum)'''),
('		for remaining < threshold {','''invariant s != nil && b != nil && taken(old(b).b, old(b.off), *old(s), *s, *b, threshold, nbBits, charnum, gotTotal, remaining, previous0, bitCount)
decreases threshold'''),
('		for i, v := range norm {','invariant s != nil && kept(*old(s), *s) && len(symbolNext) == 256 && lows(*s, i, highThreshold) && counts(*s, symbolNext, i) && small(*s, i)'),
('		for ss, v := range norm {','invariant s != nil && kept(*old(s), *s) && going(*s, ss, 0, highThreshold, position) && smalls(*s)'),
('			for i := 0; i < int(v); i++ {','invariant 0 <= i && (i == 0 || i <= int(v)) && s != nil && kept(*old(s), *s) && going(*s, ss, i, highThreshold, position) && smalls(*s)\ndecreases int(v) - i'),
('				for position > highThreshold {','invariant gone(*s, ss, i, highThreshold, position)\ndecreases rest(*s, position)'),
('		for u := range s.decTable {','invariant s != nil && kept(*old(s), *s) && built(*s, symbolNext, u) && smalls(*s)'),
('	for b.off > 0 {','invariant b != nil && filling(*old(b), *b)\ndecreases b.off'),
('		for br.off >= 8 {\n			br.fillFast()\n			tmp[off+0] = s1.nextFast(br, s.decTable)',MAIN),
('		for br.off >= 8 {\n			br.fillFast()\n			tmp[off+0] = s1.next(br, s.decTable)',MAIN),
('	for {','invariant s != nil && br != nil && same(*old(s), *s) && len(s.Out) < 255 && turned(*old(s), in, s.Out, s1, s2, *br)\ndecreases 1000 - len(s.Out)'),
]
FR='func (b *bitReader) '; FD='func (d *decoder) '
FCONTRACTS={'func (b *byteReader) init(':'''requires b != nil
ensures b != nil && b.off == 0 && eq(b.b, in)''','func (s *Scratch) readNCount(':'''requires s != nil && len(s.norm) == 256
requires b != nil && b.off == 0 && len(b.b) <= 127 && low6(b.b, b.off)
ensures s != nil && b != nil && eq(old(b).b, b.b)
ensures result == nil ==> valid(*s) && s.actualTableLog <= 6 && 2 <= s.symbolLen && apart(*old(s), *s)
ensures result == nil ==> 0 <= b.off && b.off <= len(b.b) && read(old(b).b, old(b.off), *s, b.off)
ensures result != nil && 4 <= len(old(b).b) ==> few(old(b).b, old(b.off))''','func (b *byteReader) advance(':'''requires b != nil && 0 <= b.off && b.off <= len(b.b) && n <= 1<<20 && len(b.b) <= 127
ensures b != nil && moved(old(b.off), b.off, n) && eq(old(b).b, b.b)''','func (b byteReader) Uint32() ':'''requires 0 <= b.off && b.off <= len(b.b) && len(b.b)-b.off >= 4
ensures word(b.b, b.off, result)''','func (b byteReader) remain() ':'''requires 0 <= b.off && b.off <= len(b.b)
ensures result == len(b.b)-b.off''','func (s *Scratch) buildDtable(':'''requires s != nil && valid(*s)
ensures s != nil && kept(*old(s), *s)
ensures result == nil ==> table(*s)
ensures result != nil ==> sole(*s)''','func highBits(':'requires val != 0 && val < 1<<16\nensures log2(val, n)','func tableStep(':'requires tableSize <= 512\nensures steps(tableSize, result)',FR+'init(':'''requires b != nil && len(in) < 1<<40
ensures b != nil && (result == nil ==> starts(*b, in)) && (result != nil ==> empty(in))''',FR+'getBits(':'''requires b != nil && n <= 16 && reads(*b) && can(*b, n)
ensures b != nil && got(*old(b), *b, n, result)''',FR+'getBitsFast(':'''requires b != nil && 1 <= n && n <= 16 && b.bitsRead < 64 && reads(*b) && can(*b, n)
ensures b != nil && got(*old(b), *b, n, result)''',FR+'fillFast(':'''requires b != nil && reads(*b) && 4 <= b.off
ensures b != nil && filled(*old(b), *b)''',FR+'fill(':'''requires b != nil && reads(*b)
ensures b != nil && filled(*old(b), *b)''',FR+'fillFastStart(':'''requires b != nil && 8 <= b.off && within(*b)
ensures b != nil && first64(*old(b), *b)''',FR+'finished(':'''requires b != nil
ensures result == (b.bitsRead >= 64 && b.off == 0)''',FR+'close(':'''requires b != nil
ensures b != nil && (result == nil) == (old(b).bitsRead <= 64)''',FD+'init(':'''requires d != nil && br != nil && tableLog <= 16 && reads(*br) && can(*br, tableLog)
ensures d != nil && br != nil && got(*old(br), *br, tableLog, d.state)''',FD+'next(':'''requires d != nil && br != nil && int(d.state) < len(dt) && dt[d.state].nbBits <= 16 && reads(*br) && can(*br, dt[d.state].nbBits)
ensures d != nil && br != nil && stepped(*old(d), *d, *old(br), *br, dt, result)''',FD+'nextFast(':'''requires d != nil && br != nil && int(d.state) < len(dt) && 1 <= dt[d.state].nbBits && dt[d.state].nbBits <= 16 && br.bitsRead < 64 && reads(*br) && can(*br, dt[d.state].nbBits)
ensures d != nil && br != nil && stepped(*old(d), *d, *old(br), *br, dt, result)''',FD+'finished(':'''requires d != nil && br != nil && int(d.state) < len(dt)
ensures result == (br.bitsRead >= 64 && br.off == 0 && dt[d.state].nbBits > 0)''',FD+'final(':'''requires d != nil && int(d.state) < len(dt)
ensures result == dt[d.state].symbol''','func Decompress(':'''requires s != nil && len(s.norm) == 256 && s.DecompressLimit == 255 && len(b) <= 127 && low6(b, 0)
ensures result1 == nil && len(result0) <= 255 ==> weighs(b, result0)
ensures result1 != nil || 255 < len(result0) ==> weightless(b)
ensures eq(b, old(b))''','func (s *Scratch) decompress(':'''requires s != nil && valid(*s) && table(*s) && s.actualTableLog <= 6 && len(s.Out) == 0 && s.DecompressLimit == 255 && len(in) < 1<<40
ensures s != nil && (result == nil ==> decoded(*old(s), in, s.Out)) && (result != nil ==> nothing(*old(s), in))'''}
F=Package('fsego','fse',['decompress.go','bitreader.go','bytereader.go','fse.go'],FCUTS,FLOOPS,FCONTRACTS)
os.makedirs(os.path.join(HERE,'fsego'),exist_ok=True)
F.write('fse.go','import (\n\t"errors"\n\t"fmt"\n\t"io"\n\t"math"\n)\n','const (\n'+'\n'.join(map(F.const,['tablelogAbsoluteMax','minTablelog','maxSymbolValue']))+'\n)\n',
 '// Scratch has the fields of fse\'s that Decompress uses.\ntype Scratch struct {\n'+F.fields('Scratch',['norm','decTable','Out','DecompressLimit','symbolLen','actualTableLog','zeroBits'])+'\n}\n',
 F.decl('type decSymbol struct'),F.decl('type decoder struct'),*map(F.fn,['func tableStep(','func (s *Scratch) readNCount(','func (s *Scratch) buildDtable(','func (d *decoder) init(','func (d *decoder) next(','func (d *decoder) nextFast(','func (d *decoder) finished(','func (d *decoder) final(','func (s *Scratch) decompress(','func Decompress(']))
F.write('reader.go','import (\n\t"errors"\n\t"io"\n\t"math/bits"\n)\n',F.decl('type byteReader struct'),*map(F.fn,['func (b *byteReader) init(','func (b *byteReader) advance(','func (b byteReader) Uint32() ','func (b byteReader) remain() ']),
 F.decl('type bitReader struct'),*map(F.fn,['func highBits(','func (b *bitReader) init(','func (b *bitReader) getBits(','func (b *bitReader) getBitsFast(','func (b *bitReader) fillFast(','func (b *bitReader) fill(','func (b *bitReader) fillFastStart(','func (b *bitReader) finished(','func (b *bitReader) close(']))
F.done()

# fse's Compress, which encodes the weights of a Huffman table for huff0.
ALIAS='go2lean has no two names for the same memory'
BWP=ALIAS+': the bit writer is a variable, not a field, and the two states get it and the tables as parameters'
OLD='go2lean has no capacity: the memory is new, and its contract says nothing of what is in it'
WCUTS=[
('''	s, err := s.prepare(in)
	if err != nil {
		return nil, err
	}
	defer s.cleanup()
''','	s.br = byteReader{b: slices.Clone(in)}\n','prepare is one line: the reader gets a copy of in. What else it does is for the size of the output, for decoding, and for a Scratch without a histogram or a TableLog'),
('	err = s.normalizeCount()\n','	err := s.normalizeCount()\n','prepare is one line: the reader gets a copy of in. What else it does is for the size of the output, for decoding, and for a Scratch without a histogram or a TableLog'),
('''	if false {
		err = s.validateNorm()
		if err != nil {
			return nil, err
		}
	}

''','','what Go never runs is left out'),
('	err = s.compress(in)\n','	bw := new(bitWriter)\n	err = s.compress(in, bw)\n',BWP),('	s.Out = s.bw.out\n	// Check if we compressed.\n	if len(s.Out) >= len(in) {\n		return nil, ErrIncompressible\n	}\n	return s.Out, nil\n','	s.Out = slices.Clone(bw.out)\n	// Check if we compressed.\n	if len(s.Out) >= len(in) {\n		return nil, ErrIncompressible\n	}\n	return s.Out, nil\n',BWP),
('func (s *Scratch) compress(src []byte) error {\n','func (s *Scratch) compress(src []byte, bw *bitWriter) error {\n',BWP),
('	tt := s.ct.symbolTT[:256]\n	s.bw.reset(s.Out)\n','	bw.reset(slices.Clone(s.Out))\n',BWP),
('	bw         *bitWriter\n	stateTable []uint16\n','',BWP),
('func (c *cState) init(bw *bitWriter, ct *cTable, tableLog uint8, first symbolTransform) {\n	c.bw = bw\n	c.stateTable = ct.stateTable\n\n','func (c *cState) init(stateTable []uint16, first symbolTransform) {\n',BWP),
('func (c *cState) encode(symbolTT','func (c *cState) encode(bw *bitWriter, stateTable []uint16, symbolTT',BWP),('func (c *cState) encodeZero(symbolTT','func (c *cState) encodeZero(bw *bitWriter, stateTable []uint16, symbolTT',BWP),
('func (c *cState) flush(tableLog','func (c *cState) flush(bw *bitWriter, tableLog',BWP),
('	c.bw.','	bw.',BWP),('	c.state = c.stateTable[','	c.state = stateTable[',BWP),('	s.bw.','	bw.',BWP),('init(&s.bw, &s.ct, s.actualTableLog, tt[','init(s.ct.stateTable, s.ct.symbolTT[',BWP),
('.encode(tt[','.encode(bw, s.ct.stateTable, s.ct.symbolTT[',BWP),('.encodeZero(tt[','.encodeZero(bw, s.ct.stateTable, s.ct.symbolTT[',BWP),('.flush(s.actualTableLog)','.flush(bw, s.actualTableLog)',BWP),
('''	if cap(s.Out) < maxHeaderSize {
		s.Out = make([]byte, 0, s.br.remain()+maxHeaderSize)
	}
''','',OLD),
('	out := s.Out[:maxHeaderSize]\n','	out := room(maxHeaderSize)\n',OLD),
]
HEADS='go2lean has no range over a part of an array: the loop goes over a copy'
WCUTS+=[
('for i, cnt := range s.count[:s.symbolLen] {','for i, cnt := range headCount(s.count, s.symbolLen) {',HEADS),
('range s.norm[:s.symbolLen-1] {','range head(s.norm, s.symbolLen-1) {',HEADS),('range s.norm[:s.symbolLen] {','range head(s.norm, s.symbolLen) {',HEADS),
]
AL2=ALIAS+': buildCTable says s.ct.tableSymbol, s.ct.stateTable and s.ct.symbolTT for its tableSymbol, table and symbolTT'
WCUTS+=[('// If existing tables a re big enough, they are simply re-used.\n','',OLD),
('''	// get tableSymbol that is big enough.
	if cap(s.ct.tableSymbol) < tableSize {
		s.ct.tableSymbol = make([]byte, tableSize)
	}
	s.ct.tableSymbol = s.ct.tableSymbol[:tableSize]

''','	s.ct.tableSymbol = make([]byte, tableSize)\n',OLD),
('''	if cap(s.ct.stateTable) < ctSize {
		s.ct.stateTable = make([]uint16, ctSize)
	}
	s.ct.stateTable = s.ct.stateTable[:ctSize]

	if cap(s.ct.symbolTT) < 256 {
		s.ct.symbolTT = make([]symbolTransform, 256)
	}
	s.ct.symbolTT = s.ct.symbolTT[:256]
''','	s.ct.stateTable = make([]uint16, ctSize)\n	s.ct.symbolTT = make([]symbolTransform, 256)\n',OLD),
('	s.allocCtable()\n	tableSymbol := s.ct.tableSymbol[:tableSize]\n','	s.allocCtable()\n',AL2),('	// Build table\n	table := s.ct.stateTable\n','	// Build table\n',AL2),
('		total := int16(0)\n		symbolTT := s.ct.symbolTT[:s.symbolLen]\n','		total := int16(0)\n',AL2),
('	tableSymbol[highThreshold] =','	s.ct.tableSymbol[highThreshold] =',AL2),('	tableSymbol[position] =','	s.ct.tableSymbol[position] =',AL2),
('range tableSymbol {','range s.ct.tableSymbol {',AL2),('	table[cumul[v]] =','	s.ct.stateTable[cumul[v]] =',AL2),('	symbolTT[i].','	s.ct.symbolTT[i].',AL2),
('			for range v {\n','			for r := range v {\n				_ = r\n','the invariant needs a name for the number of the round, which Go then has to use'),
]
WCUTS+=[
('	for i := range nbBytes {\n','	for i := uint8(0); i < nbBytes; i++ {\n','go2lean has no range over a uint8'),
('	b.out = out\n','	b.out = slices.Clone(out)\n',ALIAS),
]
WCUTS+=[('	for i, v := range s.count[:] {\n','	for i, v := range s.count {\n','go2lean has no slice of an array here')]
# What holds while the zeros behind a zero are written: those before start are, those up to charnum are not.
OWED='''invariant counting(*s, start, remaining, true, bitStream, bitCount, out, outP) && space(*s, start, remaining, true, bitCount, outP)
invariant 1 <= bitCount && bitCount+uint(charnum) <= uint(start)+28 && roomy(*s, out) && zeros(*s, start, charnum)'''
WLOOPS=counts('')+[('	for i := uint8(0); i < nbBytes; i++ {',ALIGN),
('		for ; len(src) >= 4; src = src[:len(src)-4] {','''invariant s != nil && bw != nil && clean(*bw) && bw.nBits <= 63 && pre(src, old(src)) && int(len(src))%4 == 0 && held(*s, old(src), src, c1.state, c2.state, *bw)
decreases len(src)''',True),
('	for remaining > 1 {','''invariant counting(*s, charnum, remaining, previous0, bitStream, bitCount, out, outP) && space(*s, charnum, remaining, previous0, bitCount, outP)
invariant 1 <= bitCount && bitCount <= 16 && roomy(*s, out) && power(threshold, nbBits) && threshold <= remaining && int(remaining) < 2*int(threshold)
decreases 300 - int(charnum)'''),
('			for s.norm[charnum] == 0 {','''invariant zeros(*s, start, charnum)
decreases 300 - int(charnum)'''),
('			for charnum >= start+24 {',OWED+'''
decreases 300 - int(start)'''),
('			for charnum >= start+3 {',OWED+'''
decreases 300 - int(start)'''),
('		for remaining < threshold {','''invariant power(threshold, nbBits) && 1 <= remaining && int(remaining) < 2*int(threshold)
decreases threshold'''),
('	for _, v := range in {\n		s.count[v]++','invariant s != nil && len(s.count) == 256'),
]
WCUTS+=[('	return s.count[:]\n','	return slices.Clone(s.count[:])\n','the memory of the histogram, as in appendHeader')]
WLOOPS+=table(KEEP+' && eq(s.Out, old(s).Out) && counted(*old(s), *s)','gone1')
FB='func (b *bitWriter) '; FC='func (c *cState) '
WCONTRACTS={**{FB+x:ECONTRACTS[FB+x] for x in ('addBits16NC(','addBits16Clean(','flush32(','flushAlign(','close(','reset(')},
FB+'addBits16ZeroNC(':'''requires b != nil && clean(*b) && bits <= 16 && b.nBits+bits <= 64
ensures b != nil && clean(*b) && added(*old(b), *b, value, bits)''',
FB+'flush(':'''requires b != nil && clean(*b) && len(b.out) < 1<<40
ensures b != nil && clean(*b) && b.nBits <= 7 && moved(*old(b), *b)''',
FC+'init(':'''requires c != nil && lands(stateTable, first)
ensures c != nil && landed(stateTable, first, c.state)''',
FC+'encode(':'''requires c != nil && bw != nil && clean(*bw) && bw.nBits <= 55 && goes(stateTable, symbolTT, c.state)
ensures c != nil && bw != nil && clean(*bw) && gone(stateTable, symbolTT, old(c).state, c.state, *old(bw), *bw)''',
FC+'encodeZero(':'''requires c != nil && bw != nil && clean(*bw) && bw.nBits <= 55 && goes(stateTable, symbolTT, c.state)
ensures c != nil && bw != nil && clean(*bw) && gone(stateTable, symbolTT, old(c).state, c.state, *old(bw), *bw)''',
FC+'flush(':'''requires c != nil && bw != nil && clean(*bw) && bw.nBits <= 63 && tableLog <= 9 && len(bw.out) < 1<<39
ensures bw != nil && clean(*bw) && bw.nBits <= 7 && flushed(*old(bw), *bw, old(c).state, tableLog)''',
}
WCONTRACTS['func (s *Scratch) compress(']='''requires s != nil && bw != nil && ready(*s) && known(*s, src) && len(src) < 1<<30 && len(s.Out) < 1<<30
ensures s != nil && bw != nil && unwritten(*old(s), *s) && (result == nil ==> coded(*s, src, bw.out))'''
WCONTRACTS.update({
'func tableStep(':ECONTRACTS['func tableStep('],
'func highBits(':ECONTRACTS['func highBit('],
'func (s *Scratch) allocCtable(':ECONTRACTS['func (s *fseEncoder) allocCtable('].replace('aside(*old(s), *s)','eq(s.Out, old(s).Out) && counted(*old(s), *s)'),
'func (b byteReader) remain() ':'''requires 0 <= b.off && b.off <= len(b.b)
ensures result == len(b.b)-b.off''',
'func (s *Scratch) normalizeCount(':'''requires s != nil && tally(*s)
ensures s != nil && uncounted(*old(s), *s) && (result == nil ==> shared(*s))''',
'func (s *Scratch) normalizeCount2(':'''requires s != nil && tally(*s)
ensures s != nil && uncounted(*old(s), *s) && (result == nil ==> shared(*s))''',
'func (s *Scratch) writeCount(':'''requires s != nil && valid(*s) && weights(*s)
ensures result == nil && s != nil && same(*old(s), *s) && counted(*old(s), *s) && tabled(*s, s.Out)''',
'func (s *Scratch) buildCTable(':'''requires s != nil && valid(*s) && two(*s)
ensures result == nil && s != nil && same(*old(s), *s) && eq(s.Out, old(s).Out) && counted(*old(s), *s) && ready(*s)''',
'func (s *Scratch) countSimple(':'''requires s != nil && len(s.count) == 256
ensures s != nil''',
'func (s *Scratch) minTableLog(':'''requires s != nil && 0 <= s.br.off && s.br.off+2 <= len(s.br.b) && len(s.br.b) <= 255 && 2 <= s.symbolLen && s.symbolLen <= 12
ensures result <= 5''',
'func (s *Scratch) optimalTableLog(':'''requires s != nil && s.TableLog == 6 && 0 <= s.br.off && s.br.off+2 <= len(s.br.b) && len(s.br.b) <= 255 && 2 <= s.symbolLen && s.symbolLen <= 12
ensures s != nil && (s.actualTableLog == 5 || s.actualTableLog == 6) && unlogged(*old(s), *s)''',
'func (s *Scratch) Histogram(':'''requires s != nil && len(s.count) == 256
ensures len(result) == 256''',
'func (s *Scratch) HistogramFinished(':'''requires s != nil
ensures s != nil && finished(*old(s), *s, maxSymbol, maxCount)''',
'func Compress(':'''requires s != nil && gathered(*s, in) && len(in) <= 255 && s.TableLog == 6
ensures s != nil && len(s.count) == 256 && len(s.norm) == 256 && eq(old(in), in) && (len(in) > 1 ==> eq(s.br.b, in))
ensures result1 == nil ==> written(old(in), result0)''',
})
for x in ('func (b byteReader) remain() ','func highBits(','func tableStep(','func Compress(','func (s *Scratch) countSimple(','func (s *Scratch) minTableLog(','func (s *Scratch) optimalTableLog(','func (s *Scratch) writeCount(','func (s *Scratch) normalizeCount(','func (s *Scratch) normalizeCount2(','func (s *Scratch) allocCtable(','func (s *Scratch) buildCTable('): WCONTRACTS.setdefault(x,'ensures true')
# compress in pieces, because a proof of the whole is too large: what comes before its loops, and each loop. They get where to begin as a number.
PARTS='a function of its own, because a proof of the whole is too large'
def some(cuts,t):
    """The cuts that change t, in turn."""
    r=[]
    for c in cuts:
        if c[0] in t: r.append(c); t=t.replace(c[0],c[1])
    return r
def split(p,x,t,cuts,loops,heads):
    """The text t of the function x as a function. heads: its contract and first lines, and its last ones."""
    q=Package(p.name,p.dir,[f for f,_ in p.src],some(cuts,t),[l for l in loops if l[0]+'\n' in t or l[0] in t and l[2:]],{})
    s=p.find('^'+re.escape(x)+r'(?:.*\n)*?\}\n',x).group(0); q.src=[(f,s) for f,y in p.src if s in y][:1]
    if s.count(t)!=1: die(p.dir,'has this more than once, or no longer:\n'+t)
    r=heads[0]+q.piece(t,s[s.index(t)+len(t):].split('\n')[0])+heads[1]; q.done(); return r
WX='func (s *Scratch) compress('
W=Package('fencgo','fse',['compress.go','bitwriter.go','bytereader.go','fse.go'],[],[],{})
w=W.find('^'+re.escape(WX)+r'(?:.*\n)*?\}\n',WX).group(0)
WLOOP=('		for ; len(src) >= 4; src = src[:len(src)-4] {','invariant bw != nil && clean(*bw) && bw.nBits <= 63 && pre(src, all) && int(len(src))%4 == 0 && held(*s, all, src, c1.state, c2.state, *bw)\ndecreases len(src)',True)
SAYS='s != nil && bw != nil && ready(*s) && known(*s, {0}) && len({0}) < 1<<30 && len(s.Out) < 1<<30'
def holds(n,a,b,w='src',most=63): return f'bw != nil && clean(*bw) && bw.nBits <= {most} && halfway(*s, {w}, {n}, {a}.state, {b}.state, *bw)'
first=w[w.index('	// Our two states'):w.index('	src = src[:ip]\n')]; WPARTS=[split(W,WX,first,WCUTS,[],('// first writes two to five symbols, so that the number of those that are left is divisible by 4.\n//\n'+lean(f"""requires {SAYS.format("src")} && len(src) > 2 && bw.nBits == 0 && bw.bitContainer == 0 && eq(bw.out, s.Out)
ensures 0 <= left && left < len(src) && int(left)%4 == 0 && {holds("left","r1","r2",most=27)}""")+'func (s *Scratch) first(src []byte, bw *bitWriter) (r1, r2 cState, left int) {\n','	return c1, c2, ip\n}\n'))]
WCALLS=[(first+'	src = src[:ip]\n','	c1, c2, ip := s.first(src, bw)\n',PARTS)]
for x,doc,small in (('fours','is for tables of up to 8 bits without symbols of 0 bits',1),('foursTwice','is for the other tables without symbols of 0 bits',0),('foursZero','is for tables of up to 8 bits',1),('foursZeroTwice','is for all tables',0)):
    t=re.findall(r'^\t\tfor ; .*\{\n(?:.*\n)*?\t\t\}\n',w,re.M)[len(WPARTS)-1]
    WPARTS.append(split(W,WX,t,WCUTS,[WLOOP],(f'// {x} {doc}. It writes the first ip symbols, four at a time.\n//\n'+lean(f"""requires {SAYS.format("all")}{" && s.actualTableLog <= 8" if small else ""} && 0 <= ip && ip <= len(all) && int(ip)%4 == 0
requires {holds("ip","c1","c2","all")}
ensures {holds(0,"r1","r2","all")}""")+f'func (s *Scratch) {x}(all []byte, ip int, bw *bitWriter, c1, c2 cState) (r1, r2 cState) {{\n	src := all[:ip]\n','	return c1, c2\n}\n')))
    WCALLS.append((t,f'		c1, c2 = s.{x}(src, ip, bw, c1, c2)\n',PARTS))
# The pieces get src as it was and a number, where fse makes src shorter. So nothing else behind the first piece may use either.
left=w[w.index(first)+len(WCALLS[0][0]):]
for a,_,_ in WCALLS[1:]: left=left.replace(a,'')
if m:=re.search(r'^.*\b(?:src|ip)\b.*$',left,re.M): die('fse/compress.go: compress uses src or ip outside its loops, where the model has other values for them:\n'+m.group(0))
# A cut that only the pieces need is none of W's.
rest=w
for a,b,_ in WCALLS: rest=rest.replace(a,b)
code=''.join(s for _,s in W.src).replace(w,rest)
WCUTS=WCALLS+some(WCUTS,code); WLOOPS=[l for l in WLOOPS if 'len(src) >= 4' not in l[0]]
W=Package('fencgo','fse',['compress.go','bitwriter.go','bytereader.go','fse.go'],WCUTS,WLOOPS,WCONTRACTS)
os.makedirs(os.path.join(HERE,'fencgo'),exist_ok=True)
W.write('compress.go','import (\n\t"errors"\n\t"math/bits"\n\t"slices"\n)\n','const (\n'+'\n'.join(map(W.const,['minTablelog','maxSymbolValue','maxMemoryUsage','maxTableLog']))+'\n)\n',
 'var (\n\tErrIncompressible = errors.New("input is not compressible")\n\tErrUseRLE = errors.New("input is single value repeated")\n)\n',
 '// Scratch has the fields of fse\'s that Compress uses.\ntype Scratch struct {\n'+W.fields('Scratch',['count','norm','br','ct','maxCount','Out','symbolLen','actualTableLog','zeroBits','clearCount','TableLog'])+'\n}\n',
 *(W.decl(f'type {t} struct') for t in ('byteReader','cTable','symbolTransform','cState')),*map(W.fn,['func (b byteReader) remain() ','func highBits(','func tableStep(','func Compress(','func (c *cState) init(','func (c *cState) encode(','func (c *cState) encodeZero(','func (c *cState) flush(',
 'func (s *Scratch) countSimple(','func (s *Scratch) minTableLog(','func (s *Scratch) optimalTableLog(']),*WPARTS,W.fn(WX))
W.write('writer.go','import (\n\t"fmt"\n\t"slices"\n)\n',W.decl('type bitWriter struct'),W.find(r'^// bitMask16 is(?:.*\n)*?.*\} /\* up to 16 bits \*/$','bitMask16').group(0)+'\n',
 *map(W.fn,['func (b *bitWriter) '+m+'(' for m in ('addBits16NC','addBits16Clean','addBits16ZeroNC','flush','flush32','flushAlign','close','reset')]))
W.write('table.go','import (\n\t"errors"\n\t"fmt"\n)\n',W.find(r'^var rtbTable = .*$','rtbTable').group(0)+'\n',*map(W.fn,['func (s *Scratch) writeCount(','func (s *Scratch) normalizeCount(','func (s *Scratch) normalizeCount2(','func (s *Scratch) allocCtable(','func (s *Scratch) buildCTable(']))
# huff0's appendHeader, which writes the header of a Huffman table, calls fse.Compress. It is in this package, because go2lean can't use a package whose contracts import Lean files.
# These names are taken here, so huff0's have others.
def huff(t):
    t=re.sub(r'(?<![\w.])fse\.(?=[A-Z])','\0',t)
    # A tab stands before the name of a field, and that stays.
    for a,b in (('Scratch','huffScratch'),('cTable','huffTable'),('cTableEntry','huffEntry'),('ErrIncompressible','errIncompressible')): t=re.sub(r'(?<![\w.\0\t])'+a+r'\b',b,t)
    return t.replace('\0','')
HIST='s.fse.Histogram gives the memory of the histogram, which go2lean does not allow: the loops fill a copy, and SetHistogram puts it back before it is used'
WEIGHTS='huffWeight is s.huffWeight, and in is the memory of its beginning: here in is a copy, and setWeights puts back what the call has made of it'
DST='go2lean has no capacity: what is appended goes to a copy, so dst itself is never written'
APCUTS=[
('		huffWeight     = s.huffWeight[:256]\n','',WEIGHTS),('		huffWeight[n] = v\n','		s.huffWeight[n] = v\n',WEIGHTS),
('	huffWeight[maxSymbolValue] = 0\n','	s.huffWeight[maxSymbolValue] = 0\n',WEIGHTS),('(huffWeight[n]<<4)|huffWeight[n+1]','(s.huffWeight[n]<<4)|s.huffWeight[n+1]',WEIGHTS),
('	hist = hist[:256]\n	for i := range hist[:16] {\n','	for i := range 16 {\n',HIST),('		for i, v := range hist[:16] {\n','		for i := range 16 {\n			v := hist[i]\n','go2lean has no range over a part of a slice here'),
('		s.fse.HistogramFinished(huffMax, int(huffMaxCnt))\n		s.fse.TableLog = maxFSETableLog\n		b, err := fse.Compress(huffWeight[:maxSymbolValue], s.fse)\n',
 '		s.fse.SetHistogram(hist)\n		s.fse.HistogramFinished(huffMax, int(huffMaxCnt))\n		s.fse.TableLog = maxFSETableLog\n		in := front(s.huffWeight, maxSymbolValue)\n		b, err := fse.Compress(in, s.fse)\n		s.setWeights(in)\n',HIST+'; '+WEIGHTS),
('	for n := range maxSymbolValue {\n','	for n := uint8(0); n < maxSymbolValue; n++ {\n','go2lean has no range over a uint8'),
('			dst = append(dst, uint8(len(b)))\n			return append(dst, b...), nil\n','			out := slices.Clone(dst)\n			out = append(out, uint8(len(b)))\n			out = append(out, b...)\n			return out, nil\n',DST),
('	op := dst\n','	op := slices.Clone(dst)\n',DST),
]
APKEEP='s != nil && able(*s) && others(*old(s), *s)'
APLOOPS=[
('	for n := uint8(1); n < huffLog+1; n++ {','invariant 1 <= n && n <= huffLog+1 && converts(bitsToWeight, huffLog, n)\ndecreases int(huffLog) + 1 - int(n)'),
('	for i := range 16 {\n		hist[i] = 0','invariant emptied(hist, i)'),
('	for n := uint8(0); n < maxSymbolValue; n++ {','invariant n <= maxSymbolValue && '+APKEEP+' && weighed(c, huffLog, s.huffWeight, n) && tallied(hist, s.huffWeight, n)\ndecreases int(maxSymbolValue) - int(n)'),
('		for i := range 16 {\n			v := hist[i]','invariant topped(hist, i, huffMax, huffMaxCnt)'),
('	for n := uint16(0); n < uint16(maxSymbolValue); n += 2 {','invariant n%2 == 0 && n <= uint16(maxSymbolValue)+1 && packed(dst, op, s.huffWeight, maxSymbolValue, n)\ndecreases int(maxSymbolValue) + 1 - int(n)'),
]
APCONTRACTS={'func (c cTable) appendHeader(':"""requires s != nil && able(*s) && fits(c, huffLog, symbolLen) && len(dst) < 1<<45
ensures s != nil && able(*s) && others(*old(s), *s) && untouched(old(c), c) && eq(old(dst), dst)
ensures result1 == nil ==> headed(c, huffLog, symbolLen, old(dst), result0)
ensures result1 != nil ==> eq(old(dst), result0) && symbolLen > 129 && result1 == errIncompressible"""}
AP=Package('fencgo','huff0',['huff0.go','compress.go'],APCUTS,APLOOPS,APCONTRACTS)
AP.find(r'^\tmaxSymbolValue = '+W.const('maxSymbolValue').split()[-1]+'$','the same maxSymbolValue as fse')
W.write('header.go','import (\n\t"errors"\n\t"slices"\n)\n','const '+AP.const('tableLogMax').strip()+'\n','var errIncompressible = errors.New("input is not compressible")\n',
 '// huffScratch has the fields of huff0\'s Scratch that the proofs of the encoder speak of.\n'+huff('type Scratch struct {\n'+AP.fields('Scratch',['count','symbolLen','actualTableLog','prevTableLog','prevTable','cTable','fse','huffWeight'])+'\n}\n'),
 huff(AP.decl('type cTable ')),huff(AP.decl('type cTableEntry struct')),*map(W.fn,['func (s *Scratch) Histogram(','func (s *Scratch) HistogramFinished(']),huff(AP.fn('func (c cTable) appendHeader(')))
AP.done()
W.done()

# huff0's buildCTableLog, which makes the codes of a Huffman table.
NODES='go2lean has no two names for the same memory: nodes and huffNode are s.nodes, which begins at its second element here; the first is the variable barrier, and at reads either'
NEAR='''			for ; nBitsToDecrease > 1; nBitsToDecrease-- {
				highPos := rankLast[nBitsToDecrease]
				lowPos := rankLast[nBitsToDecrease-1]
				if highPos == noSymbol {
					continue
				}
				if lowPos == noSymbol {
					break
				}
				highTotal := huffNode[highPos].count()
				lowTotal := 2 * huffNode[lowPos].count()
				if highTotal <= lowTotal {
					break
				}
			}
'''
ASSIGN='''	for n, val := range t {
		nbits := val.nBits & 15
		v := valPerRank[nbits]
		t[n].val = v
		valPerRank[nbits] = v + 1
	}

	return nil
}
'''
ENDS='go2lean says how a loop ended only if its condition calls nothing: this is what the call returns'
PART='go2lean has no range over a part of an array: counts gives a copy of it'
TREECUTS=[
('	type rankPos struct {\n		base    uint32\n		current uint32\n	}\n\n','','go2lean has no types inside functions'),
('	nodes := s.nodes[:huffNodesLen+1]\n	s.nodes = nodes\n	nodes = nodes[1 : huffNodesLen+1]\n','	s.nodes = room(huffNodesLen)\n',NODES),
(NEAR,'			nBitsToDecrease = nearest(s.nodes, rankLast, nBitsToDecrease)\n','the search for a rank is a function: go2lean says how a loop with a return ended, and not one with a break'),
('		const noSymbol = 0xF0F0F0F0\n','','nearest needs this constant too'),
('prev := nodes[','prev := s.nodes[',NODES),('			prev = nodes[','			prev = s.nodes[',NODES),('			nodes[pos&','			s.nodes[pos&',NODES),('		nodes[pos&','		s.nodes[pos&',NODES),
('	huffNode := s.nodes[1 : huffNodesLen+1]\n	//huffNode = huffNode[: huffNodesLen]\n','',NODES),
('''	huffNode := s.nodes[1 : huffNodesLen+1]

	// This overlays the slice above, but allows "-1" index lookups.
	// Different from reference implementation.
	huffNode0 := s.nodes[0 : huffNodesLen+1]
''','	var barrier nodeElt\n',NODES),
('	huffNode0[0].setCount(','	barrier.setCount(',NODES),('huffNode0[lowS+1].count()','at(s.nodes, barrier, lowS)',NODES),('huffNode0[lowN+1].count()','at(s.nodes, barrier, lowN)',NODES),
('huffNode0[n1+1]','s.nodes[n1]',NODES),('huffNode0[n2+1]','s.nodes[n2]',NODES),
('	for _, v := range huffNode[:nonNullRank+1] {\n		nbPerRank[v.nbBits()]++\n','	for i := range int(nonNullRank) + 1 {\n		nbPerRank[s.nodes[i].nbBits()]++\n','go2lean has no range over a part of a slice here'),
('	for _, v := range huffNode[:nonNullRank+1] {\n		s.cTable[v.symbol()].nBits = v.nbBits()\n','	for i := range int(nonNullRank) + 1 {\n		s.cTable[s.nodes[i].symbol()].nBits = s.nodes[i].nbBits()\n','go2lean has no range over a part of a slice here'),
('		huffNode[n].setNbBits(huffNode[huffNode[n].parent()].nbBits() + 1)\n','		up := huffNode[n].parent()\n		huffNode[n].setNbBits(huffNode[up].nbBits() + 1)\n','go2lean has no call inside an index here'),
('for huffNode[nonNullRank].count() == 0 {','for uint32(huffNode[nonNullRank]) == 0 {',ENDS),('c > prev.count() {','c > uint32(prev) {',ENDS),
('for huffNode[n].nbBits() > maxNbBits','for uint8(huffNode[n]>>56) > maxNbBits',ENDS),('for huffNode[n].nbBits() == maxNbBits','for uint8(huffNode[n]>>56) == maxNbBits',ENDS),
('huffNode[','s.nodes[',NODES),
('	for _, v := range s.count[:s.symbolLen] {\n','	for i, v := range counts(s.count, s.symbolLen) {\n		_ = i\n',PART),('	for n, c := range s.count[:s.symbolLen] {','	for n, c := range counts(s.count, s.symbolLen) {',PART),
('	for n := range rank[:maxBitLength] {','	for n := range maxBitLength {','go2lean has no range over a part of an array'),('	for i := range rankLast[:] {','	for i := range rankLast {','go2lean has no range over a part of an array'),
('''	if cap(s.cTable) < maxSymbolValue+1 {
		s.cTable = make([]cTableEntry, s.symbolLen, maxSymbolValue+1)
	} else {
		s.cTable = s.cTable[:s.symbolLen]
		for i := range s.cTable {
			s.cTable[i] = cTableEntry{}
		}
	}
''','	s.cTable = make([]cTableEntry, s.symbolLen)\n','go2lean has no capacity: the table is new memory'),
('	t := s.cTable[:s.symbolLen]\n'+ASSIGN,'	t := slices.Clone(s.cTable)\n'+ASSIGN.replace('t[n].val','s.cTable[n].val'),'t is s.cTable, which go2lean does not allow: the loop goes over a copy, of which it reads each element before the element is written'),
]
K='s != nil && kept(*old(s), *s) && '
E='s != nil && emptied(*old(s), *s) && '
TREELOOPS=[
('	for i, v := range counts(s.count, s.symbolLen) {','invariant '+K+'len(s.nodes) == 512 && tallied(*s, rank, i)'),
('	for n := maxBitLength; n > 0; n-- {','invariant '+K+'len(s.nodes) == 512 && 0 <= n && summed(*s, rank, n)\ndecreases n'),
('	for n := range maxBitLength {','invariant '+K+'len(s.nodes) == 512 && copied(*s, rank, n)'),
('	for n, c := range counts(s.count, s.symbolLen) {','invariant '+K+'sorting(*s, rank, n)'),
('		for pos > rank[r].base && c > uint32(prev) {','invariant '+K+'moving(*s, rank, n, c, r, pos, prev)\ndecreases pos'),
('	for uint8(s.nodes[n]>>56) > maxNbBits {','invariant '+K+'relined(*old(s), *s) && cutting(*old(s), *s, lastNonNull, n, totalCost)\ndecreases n'),
('	for uint8(s.nodes[n]>>56) == maxNbBits {','invariant skipping(*s, lastNonNull, n)\ndecreases n'),
('		for i := range rankLast {','invariant blank(rankLast, i)'),
('			for pos := int(n); pos >= 0; pos-- {','invariant finding(*s, rankLast, lastNonNull, currentNbBits, pos)\ndecreases pos + 1'),
('		for totalCost > 0 {','invariant '+K+'relined(*old(s), *s) && paying(*s, rankLast, lastNonNull, n, totalCost)\ndecreases totalCost'),
('			for (nBitsToDecrease <= tableLogMax) && (rankLast[nBitsToDecrease] == noSymbol) {','invariant seeking(rankLast, nBitsToDecrease, totalCost)\ndecreases 13 - int(nBitsToDecrease)'),
('		for totalCost < 0 { /* Sometimes, cost correction overshoot */','invariant '+K+'relined(*old(s), *s) && totalCost <= 0 && paying(*s, rankLast, lastNonNull, n, totalCost)\ndecreases -totalCost'),
('				for uint8(s.nodes[n]>>56) == maxNbBits {','invariant skipping(*s, lastNonNull, n)\ndecreases n'),
('	for uint32(s.nodes[nonNullRank]) == 0 {','invariant '+E+'ending(*s, nonNullRank)\ndecreases nonNullRank'),
('	for n := nodeNb; n <= nodeRoot; n++ {','invariant '+E+'filling(*s, nonNullRank, nodeNb, lowS, lowN, n)\ndecreases int(nodeRoot) + 1 - int(n)'),
('	for nodeNb <= nodeRoot {','invariant '+E+'growing(*s, nonNullRank, nodeNb, lowS, lowN, nodeRoot)\ndecreases int(nodeRoot) + 1 - int(nodeNb)'),
('	for n := nodeRoot - 1; n >= startNode; n-- {','invariant '+E+'falling(*s, nonNullRank, n)\ndecreases int(n)'),
('	for n := uint16(0); n <= nonNullRank; n++ {','invariant '+E+'landing(*s, nonNullRank, n)\ndecreases int(nonNullRank) + 1 - int(n)'),
('	for i := range int(nonNullRank) + 1 {\n		nbPerRank[s.nodes[i].nbBits()]++','invariant ranking(*s, nbPerRank, i)'),
('		for n := maxNbBits; n > 0; n-- {','invariant starting(*s, nonNullRank, valPerRank, n, min)\ndecreases n'),
('	for i := range int(nonNullRank) + 1 {\n		s.cTable[s.nodes[i].symbol()].nBits = s.nodes[i].nbBits()','invariant s != nil && coding(*old(s), *s) && limited(*s, nonNullRank) && started(*s, nonNullRank, valPerRank) && given(*s, i)'),
('	for n, val := range t {','invariant s != nil && coding(*old(s), *s) && limited(*s, nonNullRank) && valued(*s, nonNullRank, t, valPerRank, n)'),
]
TREECONTRACTS={
'func highBit32(':'requires val != 0\nensures isLog(val, n)',
'func makeNodeElt(':'ensures isNode(result, count, symbol)',
**{f'func (e *nodeElt) {m}(':f'requires e != nil\nensures {p}(*e, result)' for m,p in (('count','isCount'),('parent','isParent'),('symbol','isSymbol'),('nbBits','isBits'))},
**{f'func (e *nodeElt) {m}(':f'requires e != nil{r}\nensures e != nil && {p}(*old(e), *e, {x})' for m,r,p,x in (('setCount','','putCount','c'),('setParent',' && 0 <= p','putParent','p'),('setNbBits','','putBits','n'))},
'func (s *Scratch) huffSort(':'requires s != nil && asked(*s)\nensures s != nil && kept(*old(s), *s) && sorted(*s)',
'func (s *Scratch) setMaxHeight(':'requires s != nil && uneven(*s, lastNonNull)\nensures s != nil && kept(*old(s), *s) && levelled(*old(s), *s, lastNonNull, result)',
'func (s *Scratch) buildCTableLog(':'requires s != nil && asked(*s)\nensures result == nil && s != nil && coding(*old(s), *s) && coded(*s)',
}
T=Package('treego','huff0',['compress.go','huff0.go'],TREECUTS,TREELOOPS,TREECONTRACTS)
near=re.sub('^\t\t','',NEAR,flags=re.M).replace('break','return nBitsToDecrease').replace('huffNode[','nodes[')
T.write('tree.go','import (\n\t"fmt"\n\t"math/bits"\n\t"slices"\n)\n','const (\n'+T.find(r'^\tmaxSymbolValue = \d+$','the constant maxSymbolValue').group(0)+'\n'+'\n'.join(map(T.const,['tableLogMax','huffNodesLen','huffNodesMask']))+'\n\tnoSymbol = 0xF0F0F0F0\n)\n',
 T.decl('type cTableEntry struct'),'type rankPos struct {\n\tbase    uint32\n\tcurrent uint32\n}\n','// Scratch has the fields of huff0\'s that buildCTableLog uses.\ntype Scratch struct {\n'+T.fields('Scratch',['count','symbolLen','actualTableLog','cTable','nodes']).replace(' cTable //',' []cTableEntry //')+'\n}\n',
 T.fn('func highBit32('),T.decl('type nodeElt '),*map(T.fn,['func makeNodeElt(',*('func (e *nodeElt) '+m+'(' for m in ('count','parent','symbol','nbBits','setCount','setParent','setNbBits')),'func (s *Scratch) huffSort(','func (s *Scratch) setMaxHeight(','func (s *Scratch) buildCTableLog(']),
 '// nearest is the loop of setMaxHeight that looks for the rank to give up bits.\n//\n'+lean('requires 1 <= nBitsToDecrease && nBitsToDecrease <= 12 && ranked(nodes, rankLast)\nensures picked(rankLast, nBitsToDecrease, result)')+'func nearest(nodes []nodeElt, rankLast [tableLogMax + 2]uint32, nBitsToDecrease uint8) uint8 {\n'
 +lean('invariant 1 <= nBitsToDecrease && nBitsToDecrease <= old(nBitsToDecrease)\ndecreases nBitsToDecrease','\t')+near+'	return nBitsToDecrease\n}\n')
T.done()

# huff0's compress1xDo and compress4X, which write the streams.
BUF='go2lean has no capacity: buf is new memory that begins with the output, and grow makes it longer'
# The output, buf and bw.out are the same memory, and so are src and toDo. The model has copies, where a write to one of them would not be seen in the other: these two
# pieces are as long as both names are in use, so annotate.py stops at anything new there.
TAIL='''	n -= 4

	// flush leaves at most 7 bits, so four symbols (at most 4*tableLogMax
	// bits) always fit. Each chunk checks room for bytesPer4 per four
	// symbols plus the 8-byte store.
	const bytesPer4 = (7 + 4*tableLogMax) / 8
	w := bitState{c: bw.bitContainer, nb: uint(bw.nBits), pos: len(bw.out)}
	buf := bw.out[:cap(bw.out)]
	for n >= 0 {
		k := (len(buf) - w.pos - 8) / bytesPer4
		if k <= 0 {
			buf = slices.Grow(buf[:w.pos], (n/4+1)*bytesPer4+8)
			buf = buf[:cap(buf)]
			continue
		}
		for stop := max(n-4*k, -4); n > stop; n -= 4 {
			w = w.flush(buf)
			tmp := src[n : n+4]
			w = w.add(fourSymbols(cTable[tmp[3]], cTable[tmp[2]], cTable[tmp[1]], cTable[tmp[0]]))
		}
	}
	bw.bitContainer, bw.nBits, bw.out = w.c, uint8(w.nb), buf[:w.pos]
	bw.close()
	return bw.out
'''
BODY='''		toDo := src
		if len(toDo) > segmentSize {
			toDo = toDo[:segmentSize]
		}
		src = src[len(toDo):]

		idx := len(s.Out)
		s.Out = s.compress1xDo(s.Out, toDo)
		if len(s.Out)-idx > math.MaxUint16 {
			// We cannot store the size in the jump table
			return nil, ErrIncompressible
		}
		// Write compressed length as little endian before block.
		if i < 3 {
			// Last length is not written.
			length := len(s.Out) - idx
			s.Out[i*2+offsetIdx] = byte(length)
			s.Out[i*2+offsetIdx+1] = byte(length >> 8)
		}
	}

'''
def changed(t,*prs):
    for a,b in prs:
        if t.count(a)!=1: die('annotate.py: no place for',b)
        t=t.replace(a,b)
    return t
STREAMCUTS=[
('regmask.Shift64ByUint','63','the constant of internal/regmask for all processors but the 386'),
('	le.Store64(buf, s.pos, s.c)\n','	store64(buf, s.pos, s.c)\n','the store of internal/le has its contract in contracts.go'),
('	var bw = bitWriter{out: dst}\n','	bw := &bitWriter{out: slices.Clone(dst)}\n',BUF),
('	cTable := s.cTable[:256]\n','	cTable := full(s.cTable)\n','go2lean has no capacity: full makes the table 256 long, and nothing is known of what is new'),
('	for i := range nbBytes {\n','	for i := uint8(0); i < nbBytes; i++ {\n','go2lean has no range over a uint8'),
(TAIL,changed(TAIL,('bw.out[:cap(bw.out)]','grow(bw.out, len(bw.out), 0)'),('			buf = slices.Grow(buf[:w.pos], (n/4+1)*bytesPer4+8)\n			buf = buf[:cap(buf)]\n','			buf = grow(buf, w.pos, (n/4+1)*bytesPer4+8)\n'),
 ('w = w.add(fourSymbols(cTable[tmp[3]], cTable[tmp[2]], cTable[tmp[1]], cTable[tmp[0]]))','v, bits := fourSymbols(cTable[tmp[3]], cTable[tmp[2]], cTable[tmp[1]], cTable[tmp[0]])\n			w = w.add(v, bits)'),
 ('uint8(w.nb), buf[:w.pos]\n','uint8(w.nb), slices.Clone(buf[:w.pos])\n')),BUF+'; and no call with the results of another'),
('''	if false {
		if enc.nBits == 0 {
			panic("nbits 0")
		}
	}
''','','what Go never runs is left out'),
(BODY,changed(BODY,('toDo = toDo[:segmentSize]','toDo = slices.Clone(toDo[:segmentSize])'),('src = src[len(toDo):]','src = slices.Clone(src[len(toDo):])')),'go2lean has no parts of a slice in a function that writes to one: these are copies'),
('	s.Out = append(s.Out, sixZeros[:]...)\n','	s.Out = append(s.Out, 0, 0, 0, 0, 0, 0)\n','go2lean does not append an array'),
]
STREAMLOOPS=[
('	for i := uint8(0); i < nbBytes; i++ {','invariant b != nil && b.bitContainer == old(b).bitContainer && aligning(*old(b), b.out, i) && i <= nbBytes\ndecreases int(nbBytes) - int(i)'),
('	for i := len(src) & 3; i > 0; i-- {','invariant bw != nil && clean(*bw) && 0 <= i && i <= 3 && i <= len(src)%4 && int(bw.nBits) <= 11*(3-i) && eq(bw.out, dst) && ending(*s, dst, *bw, src, n, i)\ndecreases i'),
('	for n >= 0 {','invariant -4 <= n && n%4 == 0 && n+4 <= len(src) && w.nb <= 51 && w.pos <= len(dst)+2*(len(src)-n) && w.pos <= len(buf) && len(buf) < 1<<50\ninvariant writing(*s, dst, buf, w, src, n)\ndecreases 4*(n+4) + 14/(len(buf)-w.pos+1)'),
('		for stop := max(n-4*k, -4); n > stop; n -= 4 {','invariant -4 <= stop && stop <= n && stop%4 == 0 && n%4 == 0 && n+4 <= len(src) && w.nb <= 51 && w.pos <= len(dst)+2*(len(src)-n) && 6*(n-stop) <= 4*(len(buf)-w.pos-8) && len(buf) < 1<<50\ninvariant writing(*s, dst, buf, w, src, n)\ndecreases n - stop'),
('	for i := range 4 {','invariant s != nil && sameTable(*old(s), *s) && len(s.Out) <= len(old(s).Out)+6+i*(2*segmentSize+16) && 3 <= segmentSize && segmentSize < 1<<28+1 && quarters(*s, old(s).Out, old(src), src, s.Out, segmentSize, i)'),
]
SB='func (b *bitWriter) '
STREAMCONTRACTS={
'func (s bitState) flush(':'''requires waits(s) && s.nb <= 63 && 0 <= s.pos && s.pos <= len(buf)-8 && len(buf) < 1<<50
ensures waits(result) && result.nb <= 7 && len(buf) == len(old(buf)) && flushed(old(buf), buf, s, result)''',
'func (s bitState) add(':'''requires waits(s) && s.nb <= 7 && n <= 44 && below(v, n)
ensures waits(result) && joined(s, result, v, n)''',
'func fourSymbols(':'''requires small(a) && small(b) && small(c) && small(d)
ensures result1 <= 44 && below(result0, result1) && four(a, b, c, d, result0, result1)''',
SB+'addBits16Clean(':'''requires b != nil && clean(*b) && bits == 1 && value == 1 && b.nBits <= 63
ensures b != nil && clean(*b) && added(*old(b), *b, value, bits)''',
SB+'encSymbol(':'''requires b != nil && clean(*b) && len(ct) == 256 && small(ct[symbol]) && b.nBits <= 22
ensures b != nil && clean(*b) && added(*old(b), *b, ct[symbol].val, ct[symbol].nBits)''',
SB+'flushAlign(':'''requires b != nil && clean(*b) && len(b.out) < 1<<40
ensures b != nil && all(*old(b), b.out)''',
SB+'close(':'''requires b != nil && clean(*b) && b.nBits <= 63 && len(b.out) < 1<<40
ensures b != nil && closed(*old(b), b.out)''',
'func (s *Scratch) compress1xDo(':'''requires s != nil && coded(*s) && s.actualTableLog <= tableLogMax && known(*s, src) && len(src) < 1<<30 && len(dst) < 1<<35
ensures s != nil && unwritten(*old(s), *s) && eq(old(dst), dst) && eq(old(src), src) && streamed(*s, dst, src, result) && len(result) <= len(dst)+2*len(src)+16''',
'func (s *Scratch) compress4X(':'''requires s != nil && coded(*s) && s.actualTableLog <= tableLogMax && known(*s, src) && len(src) < 1<<30 && len(s.Out) < 1<<30
ensures s != nil && sameTable(*old(s), *s) && eq(old(src), src) && (result1 == nil || result1 == ErrIncompressible) && (result1 == nil ==> eq(s.Out, result0) && streamed4(*s, old(s).Out, old(src), result0))''',
}
S=Package('streamgo','huff0',['compress.go','bitwriter.go','huff0.go'],STREAMCUTS,STREAMLOOPS,STREAMCONTRACTS)
S.line(r'var sixZeros \[6\]byte')
S.write('stream.go','import (\n\t"errors"\n\t"math"\n\t"slices"\n)\n','const (\n'+S.const('tableLogMax')+'\n)\n','var '+S.find(r'^\tErrIncompressible = .*$','ErrIncompressible').group(0).strip()+'\n',
 S.decl('type cTableEntry struct'),S.decl('type cTable '),'// Scratch has the fields of huff0\'s that compress4X uses.\ntype Scratch struct {\n'+S.fields('Scratch',['actualTableLog','cTable','Out'])+'\n}\n',
 S.decl('type bitState struct'),S.decl('type bitWriter struct'),*map(S.fn,['func (s bitState) flush(','func (s bitState) add(','func fourSymbols(','func (b *bitWriter) addBits16Clean(','func (b *bitWriter) encSymbol(','func (b *bitWriter) flushAlign(','func (b *bitWriter) close(','func (s *Scratch) compress1xDo(','func (s *Scratch) compress4X(']))
S.done()

# huff0's Compress1X and Compress4X, which choose between a new table and the one that the decoder has. The functions that make the code, the header and the streams are proved in treego, fencgo and
# streamgo. Here they are trusted calls, and packgo/calls.lean says what of.
GHOST='the input is an argument for the contracts alone'
NAMES='go2lean has no two names for the same memory: these are copies'
WHICH='go2lean has no function values: four says which of compress1X and compress4X it is'
HALF='go2lean has no range over a part of an array: front gives a copy of it'
OWN='only fields that the proof does not speak of'
BEFORE='go2lean has no capacity, which lets prevTable grow back to prevLen: before is a copy of what it had then'
PACKCUTS=[
('	s, err = s.prepare(in)\n','	err = s.prepare(in)\n','go2lean has no pointer that a function returns: s is not nil here, and prepare returns it'),
('''	if false {
		// TODO: compress4Xp only slightly faster.
		const parallelThreshold = 8 << 10
		if len(in) < parallelThreshold || runtime.GOMAXPROCS(0) == 1 {
			return compress(in, s, s.compress4X)
		}
		return compress(in, s, s.compress4Xp)
	}
''','','what Go never runs is left out'),
('compress(in, s, s.compress1X)','compress(in, s, false)',WHICH),('compress(in, s, s.compress4X)','compress(in, s, true)',WHICH),
('compressor func(src []byte) ([]byte, error)','four bool',WHICH),('s.compressReused(in, compressor, wantSize)','s.compressReused(in, four, wantSize)',WHICH),
('s.Out, err = compressor(in)\n','data, failed := s.compressor(in, four)\n		s.Out, err = slices.Clone(data), failed\n',WHICH+'; '+NAMES),
('	prevLen := len(s.prevTable)\n','	before := slices.Clone(s.prevTable)\n',BEFORE),
('s.oldTable, s.prevTable, s.cTable = s.prevTable[:prevLen], s.cTable, s.oldTable[:0]\n','s.oldTable, s.prevTable, s.cTable = before, slices.Clone(s.cTable), nil\n',BEFORE+'; '+NAMES),
('fmt.Errorf("maxCount (%d) > length (%d)", maxCount, len(in))','errors.New("maxCount > length")','the text of an error'),
('fmt.Errorf(" invalid tableLog %d (%d -> %d)", s.TableLog, minTablelog, tableLogMax)','errors.New("invalid tableLog")','the text of an error'),
('keepTable := s.cTable\n','keepTable := slices.Clone(s.cTable)\n',NAMES),('s.cTable = s.prevTable\n','s.cTable = slices.Clone(s.prevTable)\n',NAMES),
('s.OutData = s.Out\n','s.OutData = slices.Clone(s.Out)\n',NAMES),('s.OutTable = s.Out\n','s.OutTable = slices.Clone(s.Out)\n',NAMES),('s.OutData = s.Out[len(s.OutTable):]\n','s.OutData = slices.Clone(s.Out[len(s.OutTable):])\n',NAMES),
('return s.Out, ','return slices.Clone(s.Out), ',NAMES),
('''	if false && !s.canUseTable(s.cTable) {
		panic("invalid table generated")
	}

''','','what Go never runs is left out'),
('s.cTable.write(s)','s.write(in)','go2lean has no field of a Scratch next to a pointer to it; '+GHOST),('s.cTable.estTableSize(s)','s.estTableSize(in)','go2lean has no field of a Scratch next to a pointer to it; '+GHOST),
*((f'{a}()',f'{a}({b})',GHOST) for a,b in (('s.buildCTable','in'),('s.buildCTableLog','in'),('s.optimalDepth','in'),('s.optimalTableLog','in'),('s.minTableLog','in'),
 (') buildCTable','in []byte'),(') optimalDepth','in []byte'),(') optimalTableLog','in []byte'),(') minTableLog','in []byte'))),
('	_ = s.count // Assert that s != nil to speed up the following loop.\n','','it does nothing'),
('	for _, v := range in {\n','	for i, v := range in {\n		_ = i\n','the invariant needs the index'),
('range s.count[:] {','range s.count {','go2lean has no range over a part of an array'),
('	for _, v := range s.count[:s.symbolLen] {\n','	for i, v := range front(s.count, s.symbolLen) {\n		_ = i\n',HALF+'; the invariant needs the index'),
('range s.count[:s.symbolLen] {','range front(s.count, s.symbolLen) {',HALF),('estimateSize(s.count[:s.symbolLen])','estimateSize(front(s.count, s.symbolLen))',HALF+', which estimateSize only reads: go2lean refuses a write to it'),
('math.MaxInt-1','1<<63-2','go2lean has no math.MaxInt: this is what it is on 64-bit systems'),
('(s *Scratch) prepare(in []byte) (*Scratch, error)','(s *Scratch) prepare(in []byte) error','go2lean has no pointer that a function returns: s is not nil here, and prepare returns it'),
('		return nil, ErrTooBig\n','		return ErrTooBig\n','as before'),('		return nil, errors.New("invalid','		return errors.New("invalid','as before'),
('''	if s == nil {
		s = &Scratch{}
	}
	if s.MaxSymbolValue == 0 {
		s.MaxSymbolValue = maxSymbolValue
	}
''','','s is not nil here; '+OWN),
('''	if s.MaxDecodedSize <= 0 || s.MaxDecodedSize > BlockSizeMax {
		s.MaxDecodedSize = BlockSizeMax
	}
''','',OWN),
('''	if cap(s.Out) == 0 {
		s.Out = make([]byte, 0, len(in))
	}
	s.Out = s.Out[:0]
''','	s.Out = nil\n','go2lean has no capacity'),
('''	if cap(s.nodes) < huffNodesLen+1 {
		s.nodes = make([]nodeElt, 0, huffNodesLen+1)
	}
	s.nodes = s.nodes[:0]
	if s.fse == nil {
		s.fse = &fse.Scratch{}
	}
''','',OWN),('	s.srcLen = len(in)\n\n	return s, nil\n','	s.srcLen = len(in)\n\n	return nil\n','as before'),
('s.prevTable, s.prevTableLog, s.oldTable = s.oldTable, s.oldTableLog, s.prevTable[:0]\n','s.prevTable, s.prevTableLog, s.oldTable = slices.Clone(s.oldTable), s.oldTableLog, nil\n',NAMES),
('''	if cap(s.prevTable) < len(src.prevTable) {
		s.prevTable = make(cTable, 0, maxSymbolValue+1)
	}
	s.prevTable = s.prevTable[:len(src.prevTable)]
	copy(s.prevTable, src.prevTable)
''','	s.prevTable = slices.Clone(src.prevTable)\n','go2lean has no capacity: the table is new memory'),
]
PACKLOOPS=[
('		for i := range s.count {','invariant s != nil && clearing(*old(s), *s, i) && logs(*old(s), *s)'),
('	for i, v := range in {','invariant s != nil && counting(*old(s), *s, in, i)'),
('		for i, v := range s.count {','invariant s != nil && topping(*old(s), *s, in, i, m, reuse)'),
('	for i, v := range s.count {','invariant s != nil && topping(*old(s), *s, in, i, m, false)'),
('	for i, v := range c[:len(hist)] {','invariant true'),
('	for i, v := range front(s.count, s.symbolLen) {\n		if v != 0 && c[i].nBits == 0 {','invariant s != nil && same(*old(s), *s)'),
('	for i, v := range front(s.count, s.symbolLen) {\n		_ = i','invariant s != nil && same(*old(s), *s) && spelled(*s, i, nonZero)'),
('	for tl := minLog; tl <= maxLog; tl++ {','invariant s != nil && two(*s, in) && minLog <= tl && minLog <= bestLog && bestLog <= maxLog && steady(*old(s), *s)\ndecreases int(maxLog) + 1 - int(tl)'),
]
def packs(four): return f'''requires s != nil && ready(*s) && len(in) > 0
ensures s != nil && ready(*s) && logs(*old(s), *s) && eq(old(in), in)
ensures err == nil ==> packs({four}, *old(s), *s, old(in), out, reUsed)
ensures err == ErrUseRLE ==> single({four}, *old(s), *s, old(in))
ensures err == ErrIncompressible ==> hard({four}, *old(s), *s, old(in))
ensures err != nil && err != ErrUseRLE && err != ErrIncompressible ==> refuses({four}, *old(s), *s, old(in))'''
PACKCONTRACTS={
'func Compress1X(':packs('false'),'func Compress4X(':packs('true'),
'func (s *Scratch) prepare(':'''requires s != nil && ready(*s) && !s.canRestore && len(in) > 0
ensures s != nil && result != ErrUseRLE && result != ErrIncompressible && (result == nil ==> prepared(*old(s), *s, in))
ensures logs(*old(s), *s)
ensures result != nil ==> same(*old(s), *s) && (len(in) > BlockSizeMax || s.TableLog != 0 && (s.TableLog < minTablelog || s.TableLog > tableLogMax))''',
'func compress(':'''requires s != nil && begun(*s, in)
ensures s != nil && ready(*s) && s.TableLog == old(s).TableLog
ensures err == nil ==> packs(four, *old(s), *s, in, out, reUsed)
ensures err == nil || err == ErrUseRLE || err == ErrIncompressible
ensures err == ErrUseRLE ==> single(four, *old(s), *s, in)
ensures err == ErrIncompressible ==> hard(four, *old(s), *s, in)''',
'func (s *Scratch) compressReused(':'''requires s != nil && usable(*s, in) && 1 <= len(in) && len(in) <= BlockSizeMax && wantSize <= len(in)
ensures s != nil && wrote(*old(s), *s) && (err == nil || err == ErrIncompressible)
ensures err == nil ==> reUsed && len(out) < len(in) && eq(s.OutData, out) && laid(four, *s, in, out)''',
'func (s *Scratch) countSimple(':'requires s != nil && begun(*s, in)\nensures s != nil && counted(*old(s), *s, in, max, reuse)',
'func (c cTable) estimateSize(':'requires len(hist) <= len(c)\nensures true',
'func (s *Scratch) canUseTable(':'requires s != nil && len(s.count) == 256 && s.symbolLen <= 256\nensures s != nil && same(*old(s), *s)',
'func (s *Scratch) minTableLog(':'requires s != nil && two(*s, in)\nensures s != nil && same(*old(s), *s) && enough(*s, result)',
'func (s *Scratch) optimalTableLog(':'requires s != nil && two(*s, in)\nensures s != nil && limited(*old(s), *s)',
'func (s *Scratch) optimalDepth(':'requires s != nil && two(*s, in)\nensures s != nil && limited(*old(s), *s)',
'func (s *Scratch) buildCTable(':'requires s != nil && two(*s, in)\nensures result == nil && s != nil && built(*old(s), *s, in)',
'func highBit32(':'requires val != 0\nensures isLog(val, n)',
'func (s *Scratch) RestorePrevTable(':'requires s != nil && ready(*s)\nensures s != nil && ready(*s) && restored(*old(s), *s) && logs(*old(s), *s) && eq(old(s).Out, s.Out)\nensures (result ==> holds(*s)) && (holds(*s) ==> result)',
'func (s *Scratch) TransferCTable(':'requires s != nil && src != nil && ready(*s) && ready(*src)\nensures s != nil && src != nil && ready(*s) && transferred(*old(s), *src, *s) && logs(*old(s), *s) && eq(old(s).Out, s.Out) && same(*old(src), *src)',
}
P=Package('packgo','huff0',['compress.go','huff0.go'],PACKCUTS,PACKLOOPS,PACKCONTRACTS)
P.write('pack.go','import (\n\t"errors"\n\t"math/bits"\n\t"slices"\n)\n','const (\n'+'\n'.join(P.find(rf'^\t{n}\s+= .*$','the constant '+n).group(0) for n in ('maxSymbolValue','tableLogMax','tableLogDefault','minTablelog','BlockSizeMax'))+'\n)\n',
 'var (\n'+'\n'.join(P.find(rf'^\t{n}\s+= .*$',n).group(0) for n in ('ErrIncompressible','ErrUseRLE','ErrTooBig'))+'\n)\n',
 P.line('type ReusePolicy ')+'\n',P.find(r'^const \(\n\t// ReusePolicyAllow(?:.*\n)*?\)$','the policies').group(0)+'\n',P.decl('type cTableEntry struct'),P.decl('type cTable '),
 '// Scratch has the fields of huff0\'s that Compress1X and Compress4X use.\ntype Scratch struct {\n'+P.fields('Scratch',PACKFIELDS)+'\n}\n',
 *map(P.fn,['func Compress1X(','func Compress4X(','func (s *Scratch) prepare(','func compress(','func (s *Scratch) compressReused(','func (s *Scratch) countSimple(','func (c cTable) estimateSize(','func (s *Scratch) canUseTable(','func (s *Scratch) minTableLog(','func (s *Scratch) optimalTableLog(',
  'func (s *Scratch) optimalDepth(','func (s *Scratch) buildCTable(','func highBit32(','func (s *Scratch) RestorePrevTable(','func (s *Scratch) TransferCTable(']))
P.done()
for d,made in Package.written.items():
    for f in glob.glob(os.path.join(HERE,d,'*.go')):
        n=os.path.basename(f); s=open(f).read()
        # check.py knows by the file and line that go2lean names whether something is in contracts.go.
        if n not in made and n not in ('contracts.go','helpers.go'): die(d,f'has {n}, which this script did not write: only contracts.go and helpers.go are written by hand')
        if x:=re.search(r'//line |/\*line ',s): die(d,f'has "{x.group(0)}" in {n}, which hides where something is')
        code=re.sub(r'//.*|/\*(?:.|\n)*?\*/|"(?:\\.|[^"\\\n])*"|`[^`]*`|\x27(?:\\.|[^\x27\\\n])*\x27',' ',s)
        if n=='helpers.go' and (x:=re.search(r'\b(?:var|const|type)\b.*',code)): die(d,f'has "{x.group(0)}" in helpers.go: a contract could use it, so it belongs in contracts.go')
