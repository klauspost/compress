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
class Package:
    """The code of a package in `dir`, for the package `name` here.
    cuts: (a piece of the code, what stands in its place, why)
    loops: (a line of the code, the comments before it), and a third part if several loops begin like that
    contracts: how a function begins, and the comments before it"""
    def __init__(p,name,dir,files,cuts,loops,contracts):
        p.name,p.dir,p.cuts,p.loops,p.contracts=name,dir,cuts,loops,contracts; p.used=set()
        p.src=[(f,open(os.path.join(ROOT,dir,f)).read()) for f in files or sorted(map(os.path.basename,glob.glob(os.path.join(ROOT,dir,'*.go')))) if not f.endswith('_test.go')]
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
        """A declaration with a body, and its doc comment."""
        return p.cut(p.find(r'^(?://.*\n)*'+re.escape(x)+r'(?:.*\{\n(?:.*\n)*?\}|.*)$',x).group(0)+'\n')
    def fn(p,x):
        t=p.decl(x)
        for a,c,*each in p.loops:
            if t.count('\n'+a+'\n')==1 or each and a in t: t=t.replace('\n'+a+'\n','\n'+lean(c,re.match(r'\t*',a).group(0))+a+'\n'); p.used.add(a)
        if x in p.contracts:
            i=t.index(x); t=t[:i]+('//\n' if i else '')+lean(p.contracts[x])+t[i:]
        return t
    def piece(p,a,b):
        """The lines from a, with the comments of the loops, to the line before b."""
        t=p.cut(p.find('^'+re.escape(a)+r'(?:.*\n)*?(?='+re.escape(b)+')',a).group(0))
        for a,c,*_ in p.loops:
            if t.count(a+'\n')==1: t=t.replace(a+'\n',lean(c,re.match(r'\t*',a).group(0))+a+'\n'); p.used.add(a)
        return t
    def write(p,file,*parts):
        t=subprocess.run(['gofmt'],input=HEAD%(p.dir,p.name)+'\n'.join(parts),capture_output=True,text=True,check=True).stdout
        open(os.path.join(HERE,p.name,file),'w').write(t)
    def done(p):
        for a in [c[0] for c in p.cuts]+[l[0] for l in p.loops]:
            if a not in p.used: die(p.dir,'no longer has this, or has it twice:\n'+a)
        if '-v' in sys.argv:
            for w in dict.fromkeys(w for _,_,w in p.cuts): print(f'{p.name}, changed:',w)

# The Go code that go2lean does not see and the proofs trust: it fills in a context for the assembly, chooses the function for the processor, loads,
# or is a function that a cut leaves out.
# A change of it stops here, so that somebody reads it: see "What is trusted" in README.md. The numbers are hashes of the file's //go:build line and the code without its doc comment.
TRUSTED={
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
 'fse/fse.go':{'func (s *Scratch) prepare(':'b598a9f3fa319f67','func (s *Scratch) cleanup(':'a5a5758e0ecf1768'},
 'fse/bytereader.go':{'func (b *byteReader) init(':'db408caf995f04a3','func (b byteReader) unread(':'826707e66cd8d195'},
 'fse/decompress.go':{'func (s *Scratch) allocDtable(':'9c83e58d74b89f4b'},
 'huff0/huff0.go':{'func (s *Scratch) prepare(':'1682476c735f6b41'},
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
# '' is the whole file: in a bit reader, in is the memory of the caller, and the contract of close does not say that it stays as it is.
SHARED={
 'zstd/bitreader.go':{'':('in','091470b28824ed63')},
 'zstd/fse_decoder.go':{'func (s *fseState) init(':('br|dt','148eab155b974ce0')},
 'zstd/seqdec.go':{'func (s *sequenceDec) init(':('br|fse|dt','7fc13b24ac2ad186'),
  'func (s *sequenceDecs) initialize(':('br|hist|out','ac35716e4f582dcc')},
 'zstd/seqdec_asm.go':{'func (s *sequenceDecs) decode(':('br|in|dt','deab54fd113561b4'),
  'func (s *sequenceDecs) executeSimple(':('out|hist|literals','382b11eb0ae524d6'),
  'func (s *sequenceDecs) decodeSyncSimple(':('br|in|dt|out|hist|dict|literals','fb4d86775cf8d8b8')},
 'zstd/fse_encoder.go':{'func (s *fseEncoder) buildCTable(':('ct|norm','0699dffb8ca07faf')},
 'zstd/blockenc.go':{'func (b *blockEnc) encodeBlock(':('buf|wr\\.out','17f7a7efb562d8e1')},
 'huff0/bitreader.go':{'':('in','1167d94d645a64c2')},
 'huff0/decompress_asm.go':{'func (d *Decoder) Decompress1X(':('src|in','b3e66c668f715bc8'),
  'func (d *Decoder) Decompress4X(':('src|in','e565e8081809210a')},
 'huff0/decompress.go':{'func ReadTable(':('in|huffWeight|hw|w|b|fse','7dbeaaaedd995f9d')},
 'huff0/huff0.go':{'func (c cTable) appendHeader(':('dst|op|hist|huffWeight|b|fse','1d0651c6fad5f00e')},
 'huff0/compress.go':{'func (s *Scratch) buildCTableLog(':('count|nodes|cTable|t','7520027361212c10'),
  'func (s *Scratch) huffSort(':('count|nodes','10e500c3c78e7533'),
  'func (s *Scratch) setMaxHeight(':('count|nodes','b363781bb4259643'),
  'func (s *Scratch) compress1xDo(':('s|dst|cTable','5b8d617d372b0494'),
  'func (s *Scratch) compress4X(':('src|toDo','0271689d17b87576')},
 'fse/bitreader.go':{'':('in','f2aade2d46ff09ea')},
 'fse/decompress.go':{'func Decompress(':('b|br|Out','fb3add00c7e01738'),
  'func (s *Scratch) buildDtable(':('norm','46a074993b042394'),
  'func (s *Scratch) decompress(':('br|bits|in|tableSymbol','47437ebef9feeee6')},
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
}
for f,xs in SHARED.items():
    s=open(os.path.join(ROOT,f)).read()
    for x,(names,h) in xs.items():
        m=re.findall('^'+re.escape(x)+r'(?:.*\n)*?\}$',s,re.M) if x else [s]
        if len(m)!=1: die(f,'has',len(m),'of',x)
        t='\n'.join(l for l in (re.sub(r'\s*//.*','',l).strip() for l in m[0].split('\n')) if re.search(rf'\b(?:{names})\b',l))
        if (got:=hashlib.sha256(t.encode()).hexdigest()[:16])!=h: die(f'{f}: the lines of "{x or f}" that say {names} have changed. They share memory, which the proofs do not see. Read them with "What is trusted" in README.md. If they are right, the number in annotate.py is now {got}.')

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
('		for remaining < threshold {','''invariant width(threshold, nbBits) && remaining < 2*threshold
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
 lean('requires i <= 2 && ext != nil && full(*ext) && rows(i, *ext)\nensures result1 == nil && result0 != nil && good(i, *result0) && standard(i, *result0)')+'func predefined(i tableIndex, ext *symbolExt) (*fseDecoder, error) {\n	f := new(fseDecoder)\n'+
 Z.piece('			switch tableIndex(i) {\n','			if err := f.buildDtable(')+'	err := f.buildDtable(ext)\n	return f, err\n}\n')
Z.done()

# huff0's Decompress1X, for amd64 and arm64, and its bit reader.
MEM='go2lean has no two names for the same memory: the reader gets a copy of the stream, which nobody writes to'
CAP='go2lean has no capacity: room is that of dst, and the output is new memory of that size'
ASM="go2lean has no address of an element: the loops in assembly get the slices that Decompress1X sets the context's pointers from"
HCUTS=[
('	bufs           *sync.Pool\n','','the pool of a Decoder, which Decompress1X does not use, is left out'),
('le.Load32(','load32(','the loads of internal/le have their contracts in contracts.go'),
('le.Load64(','load64(','the loads of internal/le have their contracts in contracts.go'),
('	b.in = in\n','	b.in = slices.Clone(in)\n',MEM),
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
ensures result1 != nil && (len(old(dst)) >= fallback8BitSize || d.actualTableLog > 8) ==> nothing4(*d, src, old(dst))'''
HCONTRACTS[DEC]='''requires d != nil && valid(*d) && 0 <= room && room < 1<<45 && len(src) < 1<<45
ensures result1 == nil ==> len(result0) <= room && decodes(*d, src, result0)
ensures result1 != nil ==> bad(src) || nothing(*d, src, room)'''
READ='func ReadTable('
S1='go2lean has one way to say which struct a result is: ReadTable writes to s, and does not return it too'
S2='go2lean has no two names for the same memory: after, before and weights give copies of parts of a slice'
S3='what ReadTable needs only for encoding, or to set up a Scratch, is left out'
S4='the call of fse.Decompress is fseWeights, whose contract huffgo/weights.lean proves from the one of fse.Decompress'
S5='the loops over the weights are a function of their own, histogram'
S6='the loops that write an entry are a function of their own, fill'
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
('''		rank := &rankStats[w]
		cTable[n] = cTableEntry{
			val:   uint16(*rank >> (w - 1)),
			nBits: uint8(d.entry),
		}

		// length is a power of two; runs of 4 or more are filled 4 at a time.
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
''','		fill(s.dt.single[rankStats[w]:rankStats[w]+length], d)\n		rankStats[w] += length\n',S6+'. '+S3+'. ReadTable says rankStats[w] for its *rank, because go2lean has no address of an element'),
('ReadTable(in []byte, s *Scratch) (s2 *Scratch, remain []byte, err error)','ReadTable(in []byte, s *Scratch) (remain []byte, err error)',S1),
('	s, err = s.prepare(nil)\n	if err != nil {\n		return s, nil, err\n	}\n	if len(in) <= 1 {\n','	if len(in) <= 1 {\n',S3),
('return s, nil, ','return nil, ',S1),('return s, in, nil','return in, nil',S1),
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

''','	ws := weights(s.huffWeight, s.symbolLen)\n',S3),
('	for n, w := range s.huffWeight[:s.symbolLen] {\n','	for n, w := range ws {\n',S2),
('		if w == 0 {\n			cTable[n] = cTableEntry{\n				val:   0,\n				nBits: 0,\n			}\n			continue\n','		if w == 0 {\n			continue\n',S3),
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
('	for n, w := range ws {','invariant s != nil && len(s.huffWeight) == 256 && s.symbolLen <= 256 && firsts(s.huffWeight, s.symbolLen, ws) && laid(*s, rankStats, n) && taken(old(in), *s, in)'),
]
HCONTRACTS[READ]='''requires s != nil && len(s.huffWeight) == 256 && len(in) < 1<<48
ensures err == nil ==> s != nil && made(*s) && taken(in, *s, remain)
ensures err != nil ==> unfit(in)'''
H=Package('huffgo','huff0',['bitreader.go','huff0.go','decompress.go','decompress_asm.go'],HCUTS,HLOOPS,HCONTRACTS)
H.write('bitreader.go','import (\n\t"errors"\n\t"fmt"\n\t"io"\n\t"math/bits"\n\t"slices"\n)\n',H.decl('type bitReaderShifted struct'),*(H.fn(x) for x in HCONTRACTS if x not in (DEC,DEC4,READ)))
H.write('decompress.go','import (\n\t"errors"\n\t"fmt"\n\t"slices"\n)\n','const (\n'+'\n'.join(map(H.const,['tableLogMax','fallback8BitSize','fastSymbols','fast8bSymbols','fast4bSymbols']))+'\n)\n\nvar '+H.find(r'^\t(ErrMaxDecodedSizeExceeded = .*)$','ErrMaxDecodedSizeExceeded').group(1)+'\n',
 H.decl('type dTable struct'),H.decl('type dEntrySingle struct'),H.decl('type Decoder struct'),H.fn(DEC),H.fn(DEC4))
H.write('table.go','import (\n\t"errors"\n\t"fmt"\n)\n',H.find(r'^\tmaxSymbolValue = \d+$','maxSymbolValue').group(0).replace('\t','const ')+'\n',
'// Scratch has the fields of huff0\'s that ReadTable makes for a Decoder.\ntype Scratch struct {\n'+H.fields('Scratch',['symbolLen','actualTableLog','dt','huffWeight'])+'\n}\n',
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
('	b.in = in\n','	b.in = slices.Clone(in)\n',COPY),('	s.dt = dt\n','	s.dt = slices.Clone(dt)\n',COPY),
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
ELOOPS+=table(KEEP,'gone')
ECONTRACTS={
'func tableStep(':'''requires tableSize <= 512
ensures steps(tableSize, result)''',
'func highBit(':'''requires val != 0 && val < 65536
ensures logOf(val, n)''',
'func (s *fseEncoder) allocCtable(':'''requires s != nil && s.actualTableLog <= 9
ensures s != nil && same(*old(s), *s) && sized(*s)''',
'func (s *fseEncoder) buildCTable(':'''requires s != nil && valid(*s)
ensures result == nil && s != nil && same(*old(s), *s) && sized(*s) && encodes(*s)''',
}
E=Package('encgo','zstd',['blockenc.go','bitwriter.go','fse_encoder.go','seqdec.go','fse_decoder.go','seqenc.go'],ECUTS,ELOOPS,ECONTRACTS)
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
E.write('ctable.go','import (\n\t"errors"\n\t"fmt"\n\t"math/bits"\n)\n',*(E.decl(f'type {t} struct') for t in ('fseEncoder','cTable')),*map(E.fn,ECONTRACTS))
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
('	b.in = in\n','	b.in = slices.Clone(in)\n',MEM),
('	b.value = binary.LittleEndian.Uint64(b.in[b.off-8:])\n','	b.value = load64(b.in, b.off-8)\n','the load is load64, which is trusted, as in the other readers'),
]
END='an invariant of go2lean holds at a break too, so the loop returns what stands behind it'
FCUTS+=[(f'			s.Out = append(s.Out, {a}.final(), {b}.final())\n			break\n',f'			s.Out = append(s.Out, {a}.final(s.decTable), {b}.final(s.decTable))\n			return br.close()\n',END) for a,b in (('s1','s2'),('s2','s1'))]+[('	}\n	return br.close()\n}\n','	}\n}\n',END)]
FCUTS+=[
('	s, err := s.prepare(b)\n	if err != nil {\n		return nil, err\n	}\n	defer s.cleanup()\n','	br := &byteReader{b: slices.Clone(b)}\n','prepare is one line: the reader gets b. What else it does is for the size of the output and for encoding, and it can only complain of a TableLog above 12, where huff0 sets none or 6'),
('	err = s.readNCount()\n','	err := s.readNCount(br)\n',ALIAS+': the reader is a parameter, not a field of the Scratch'),
('	err = s.decompress()\n','	err = s.decompress(unread(*br))\n',ALIAS+': the bit reader is a variable, not a field, and the stream is a parameter'),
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
('		for remaining < threshold {','''invariant width(threshold, nbBits) && remaining < 2*threshold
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
FCONTRACTS={'func (s *Scratch) readNCount(':'''requires s != nil && len(s.norm) == 256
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
ensures result1 != nil || 255 < len(result0) ==> weightless(b)''','func (s *Scratch) decompress(':'''requires s != nil && valid(*s) && table(*s) && s.actualTableLog <= 6 && len(s.Out) == 0 && s.DecompressLimit == 255 && len(in) < 1<<40
ensures s != nil && (result == nil ==> decoded(*old(s), in, s.Out)) && (result != nil ==> nothing(*old(s), in))'''}
F=Package('fsego','fse',['decompress.go','bitreader.go','bytereader.go','fse.go'],FCUTS,FLOOPS,FCONTRACTS)
os.makedirs(os.path.join(HERE,'fsego'),exist_ok=True)
F.write('fse.go','import (\n\t"errors"\n\t"fmt"\n\t"io"\n\t"math"\n\t"slices"\n)\n','const (\n'+'\n'.join(map(F.const,['tablelogAbsoluteMax','minTablelog','maxSymbolValue']))+'\n)\n',
 '// Scratch has the fields of fse\'s that Decompress uses.\ntype Scratch struct {\n'+F.fields('Scratch',['norm','decTable','Out','DecompressLimit','symbolLen','actualTableLog','zeroBits'])+'\n}\n',
 F.decl('type decSymbol struct'),F.decl('type decoder struct'),*map(F.fn,['func tableStep(','func (s *Scratch) readNCount(','func (s *Scratch) buildDtable(','func (d *decoder) init(','func (d *decoder) next(','func (d *decoder) nextFast(','func (d *decoder) finished(','func (d *decoder) final(','func (s *Scratch) decompress(','func Decompress(']))
F.write('reader.go','import (\n\t"errors"\n\t"io"\n\t"math/bits"\n\t"slices"\n)\n',F.decl('type byteReader struct'),*map(F.fn,['func (b *byteReader) advance(','func (b byteReader) Uint32() ','func (b byteReader) remain() ']),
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
HC='for i, cnt := range headCount(s.count, s.symbolLen) {\n'
WLOOPS=[('	'+HC+'		// already handled','invariant s != nil && uncounted(*old(s), *s) && first1(*s, i, stillToDistribute, largest, largestP)'),
('	'+HC+'		if cnt == 0 {','invariant s != nil && uncounted(*old(s), *s) && rare(*s, i, distributed, total, lowOne)'),
('		'+HC+'			if (s.norm[i] == notYetAssigned) && (cnt <= lowOne) {','invariant s != nil && uncounted(*old(s), *s) && half(*s, distributed, total) && enough(total, lowOne, toDistribute, i)'),
('	'+HC+'		if s.norm[i] == notYetAssigned {','invariant s != nil && uncounted(*old(s), *s) && rest1(*s, i, distributed, total, mid, rStep, tmpTotal)'),
('	for i := uint8(0); i < nbBytes; i++ {',"""invariant b != nil && b.bitContainer == old(b).bitContainer && aligning(*old(b), b.out, i) && i <= nbBytes
decreases int(nbBytes) - int(i)"""),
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
('		for i := uint32(0); toDistribute > 0; i = (i + 1) % (uint32(s.symbolLen)) {','decreases toDistribute'),
('	for _, v := range in {\n		s.count[v]++','invariant s != nil && len(s.count) == 256'),
]
WCUTS+=[('	return s.count[:]\n','	return slices.Clone(s.count[:])\n','the memory of the histogram, as in appendHeader')]
WLOOPS+=table(KEEP+' && eq(s.Out, old(s).Out) && counted(*old(s), *s)','gone1')
FB='func (b *bitWriter) '; FC='func (c *cState) '
WCONTRACTS={
FB+'addBits16NC(':'''requires b != nil && clean(*b) && bits <= 16 && b.nBits+bits <= 64
ensures b != nil && clean(*b) && added(*old(b), *b, value, bits)''',
FB+'addBits16ZeroNC(':'''requires b != nil && clean(*b) && bits <= 16 && b.nBits+bits <= 64
ensures b != nil && clean(*b) && added(*old(b), *b, value, bits)''',
FB+'addBits16Clean(':'''requires b != nil && clean(*b) && bits == 1 && value == 1 && b.nBits <= 63
ensures b != nil && clean(*b) && added(*old(b), *b, value, bits)''',
FB+'flush(':'''requires b != nil && clean(*b) && len(b.out) < 1<<40
ensures b != nil && clean(*b) && b.nBits <= 7 && moved(*old(b), *b)''',
FB+'flush32(':'''requires b != nil && clean(*b) && b.nBits <= 63 && len(b.out) < 1<<40
ensures b != nil && clean(*b) && b.nBits <= 31 && moved(*old(b), *b)''',
FB+'flushAlign(':'''requires b != nil && clean(*b) && len(b.out) < 1<<40
ensures b != nil && all(*old(b), b.out)''',
FB+'close(':'''requires b != nil && clean(*b) && b.nBits <= 63 && len(b.out) < 1<<40
ensures b != nil && closed(*old(b), b.out)''',
FB+'reset(':'''requires b != nil
ensures b != nil && b.bitContainer == 0 && b.nBits == 0 && eq(b.out, out)''',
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
'func (s *Scratch) allocCtable(':ECONTRACTS['func (s *fseEncoder) allocCtable(']+' && eq(s.Out, old(s).Out) && counted(*old(s), *s)',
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
W=Package('fencgo','fse',['compress.go','bitwriter.go','bytereader.go','fse.go'],WCUTS,WLOOPS,WCONTRACTS)
os.makedirs(os.path.join(HERE,'fencgo'),exist_ok=True)
W.write('compress.go','import (\n\t"errors"\n\t"math/bits"\n\t"slices"\n)\n','const (\n'+'\n'.join(map(W.const,['minTablelog','maxSymbolValue','maxMemoryUsage','maxTableLog']))+'\n)\n',
 'var (\n\tErrIncompressible = errors.New("input is not compressible")\n\tErrUseRLE = errors.New("input is single value repeated")\n)\n',
 '// Scratch has the fields of fse\'s that Compress uses.\ntype Scratch struct {\n'+W.fields('Scratch',['count','norm','br','ct','maxCount','Out','symbolLen','actualTableLog','zeroBits','clearCount','TableLog'])+'\n}\n',
 *(W.decl(f'type {t} struct') for t in ('byteReader','cTable','symbolTransform','cState')),*map(W.fn,['func (b byteReader) remain() ','func highBits(','func tableStep(','func Compress(','func (c *cState) init(','func (c *cState) encode(','func (c *cState) encodeZero(','func (c *cState) flush(',
 'func (s *Scratch) compress(','func (s *Scratch) countSimple(','func (s *Scratch) minTableLog(','func (s *Scratch) optimalTableLog(']))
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
ensures result1 != nil ==> eq(old(dst), result0) && symbolLen > 129"""}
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
ensures s != nil && sameTable(*old(s), *s) && eq(old(src), src) && (result1 == nil ==> eq(s.Out, result0) && streamed4(*s, old(s).Out, old(src), result0))''',
}
S=Package('streamgo','huff0',['compress.go','bitwriter.go','huff0.go'],STREAMCUTS,STREAMLOOPS,STREAMCONTRACTS)
S.line(r'var sixZeros \[6\]byte')
S.write('stream.go','import (\n\t"errors"\n\t"math"\n\t"slices"\n)\n','const (\n'+S.const('tableLogMax')+'\n)\n','var '+S.find(r'^\tErrIncompressible = .*$','ErrIncompressible').group(0).strip()+'\n',
 S.decl('type cTableEntry struct'),S.decl('type cTable '),'// Scratch has the fields of huff0\'s that compress4X uses.\ntype Scratch struct {\n'+S.fields('Scratch',['actualTableLog','cTable','Out'])+'\n}\n',
 S.decl('type bitState struct'),S.decl('type bitWriter struct'),*map(S.fn,['func (s bitState) flush(','func (s bitState) add(','func fourSymbols(','func (b *bitWriter) addBits16Clean(','func (b *bitWriter) encSymbol(','func (b *bitWriter) flushAlign(','func (b *bitWriter) close(','func (s *Scratch) compress1xDo(','func (s *Scratch) compress4X(']))
S.done()
