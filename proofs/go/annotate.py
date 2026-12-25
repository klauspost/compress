#!/usr/bin/env python3
"""Writes zstdgo/{fse,bytereader}.go and huffgo/{bitreader,decompress}.go: the Go code of zstd and huff0 that is proved, with contracts and loop
invariants as comments.

The code is copied by name, so it can't fall behind. The cuts list every piece of it that is left out or changed. An anchor that the code no
longer has stops the script."""
import glob,os,re,subprocess,sys
HERE=os.path.dirname(os.path.abspath(__file__)); ROOT=os.path.join(HERE,'../..')
HEAD='// Made by annotate.py from %s. Do not edit.\n\npackage %s\n\n'
def die(*a): print('FAIL: annotate.py:',*a); sys.exit(1)
def lean(s,ind=''): return ''.join(f'{ind}//lean:{l}\n' for l in s.split('\n'))
class Package:
    """The code of a package in `dir`, for the package `name` here.
    cuts: (a piece of the code, what stands in its place, why)
    loops: (a line of the code, the comments before it)
    contracts: how a function begins, and the comments before it"""
    def __init__(p,name,dir,files,cuts,loops,contracts):
        p.name,p.dir,p.cuts,p.loops,p.contracts=name,dir,cuts,loops,contracts; p.used=set()
        p.src=[open(os.path.join(ROOT,dir,f)).read() for f in files or sorted(map(os.path.basename,glob.glob(os.path.join(ROOT,dir,'*.go')))) if not f.endswith('_test.go')]
    def find(p,rx,what):
        m=[x for s in p.src for x in re.finditer(rx,s,re.M)]
        if len({x.group(0) for x in m})!=1: die(p.dir,'has',len(m),'of',what)
        return m[0]
    def const(p,n): return '\t'+p.find(r'^(?:const|\t)\s*('+n+r'\s+(?:tableIndex\s+)?= .*)$','the constant '+n).group(1)
    def line(p,x): return p.find('^'+x+'.*$',x).group(0)
    def cut(p,t):
        for a,b,_ in p.cuts:
            if a in t: t=t.replace(a,b); p.used.add(a)
        return t
    def decl(p,x):
        """A declaration with a body, and its doc comment."""
        return p.cut(p.find(r'^(?://.*\n)*'+re.escape(x)+r'(?:.*\{\n(?:.*\n)*?\}|.*)$',x).group(0)+'\n')
    def fn(p,x):
        t=p.decl(x)
        for a,c in p.loops:
            if t.count('\n'+a+'\n')==1: t=t.replace('\n'+a+'\n','\n'+lean(c,re.match(r'\t*',a).group(0))+a+'\n'); p.used.add(a)
        if x in p.contracts:
            i=t.index(x); t=t[:i]+('//\n' if i else '')+lean(p.contracts[x])+t[i:]
        return t
    def write(p,file,*parts):
        t=subprocess.run(['gofmt'],input=HEAD%(p.dir,p.name)+'\n'.join(parts),capture_output=True,text=True,check=True).stdout
        open(os.path.join(HERE,p.name,file),'w').write(t)
    def done(p):
        for a in [c[0] for c in p.cuts]+[l[0] for l in p.loops]:
            if a not in p.used: die(p.dir,'no longer has this, or has it twice:\n'+a)
        if '-v' in sys.argv:
            for w in dict.fromkeys(w for _,_,w in p.cuts): print(f'{p.name}, changed:',w)

# zstd's readNCount and buildDtable.
CUTS=[
('	return s.buildDtable(&symbolExtX[t])\n','	return nil\n',"go2lean has no address of an element of a package's variable: readAndBuild makes this call, and gets the address as a parameter"),
]
R='b != nil && b.off >= 0 && len(b.b)-b.off >= 4 && len(b.b) < 1<<62'
LOOPS=[
('	for remaining > 1 && charnum <= maxSymbol {',f'''invariant s != nil && {R}
invariant 5 <= s.actualTableLog && s.actualTableLog <= 9 && len(s.norm) == 256 && len(s.dt) == 512
invariant filled(s.norm, charnum, gotTotal)
invariant width(threshold, nbBits) && threshold <= remaining && remaining < 2*threshold
invariant 0 <= gotTotal && gotTotal+remaining <= 513
invariant (bitCount <= 7 || len(b.b)-b.off == 4) && bitCount <= 7+64*uint(charnum)
decreases 256 - int(charnum)'''),
('			for (bitStream & 0xFFFF) == 0xFFFF {',f'''invariant {R}
invariant charnum <= n0 && n0 <= 255 && (bitCount <= 7 || len(b.b)-b.off <= 5)
invariant bitCount <= 7+48*uint(charnum)+16*uint(n0)
decreases 300 - int(n0)'''),
('			for (bitStream & 3) == 3 {','''invariant run(charnum, n0, bitCount, bitStream, b.b, b.off)
decreases bitStream'''),
('			for charnum < n0 {','''invariant s != nil && 5 <= s.actualTableLog && s.actualTableLog <= 9 && charnum <= n0 && len(s.dt) == 512
invariant filled(s.norm, charnum, gotTotal)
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
ensures result == nil ==> b != nil && 0 <= b.off
ensures result == nil ==> valid(s.norm, s.symbolLen, s.actualTableLog)
ensures result == nil ==> s.symbolLen <= 53
ensures result == nil ==> s != nil && len(s.dt) == 512''',
'func (s *fseDecoder) buildDtable(':'''requires s != nil && ext != nil && full(*ext) && len(s.dt) == 512 && valid(s.norm, s.symbolLen, s.actualTableLog)
ensures result == nil ==> table(*s, *ext)''',
'func (b *byteReader) advance(':'''requires b != nil && 0 <= b.off && b.off <= len(b.b) && n <= 1<<20 && len(b.b) < 1<<62
ensures b != nil && moved(old(b.off), b.off, n) && len(b.b) == len(old(b).b)''',
'func (b byteReader) Uint32() ':'requires 0 <= b.off && b.off <= len(b.b)',
'func (b byteReader) Uint32NC() ':'requires 0 <= b.off && b.off <= len(b.b) && len(b.b)-b.off >= 4',
'func (b byteReader) remain() ':'''requires 0 <= b.off && b.off <= len(b.b)
ensures result == len(b.b)-b.off''',
}
Z=Package('zstdgo','zstd',None,CUTS,LOOPS,CONTRACTS)
consts=['tablelogAbsoluteMax','maxMemoryUsage','maxTableLog','maxTablesize','minTablelog','maxSymbolValue','debug','debugAsserts','tableLiteralLengths','tableOffsets','tableMatchLengths',
 'maxLiteralLengthSymbol','maxOffsetLengthSymbol','maxMatchLengthSymbol']
Z.write('fse.go','import (\n\t"errors"\n\t"fmt"\n)\n',Z.line('type tableIndex')+'\n','const (\n'+'\n'.join(map(Z.const,consts))+'\n)\n\nvar '+Z.find(r'^\t(maxTableSymbol = .*)$','maxTableSymbol').group(1)+'\n',
 Z.decl('type fseDecoder struct'),Z.line('type decSymbol')+'\n',Z.fn('func (d decSymbol) addBits('),Z.line('type symbolExt')+'\n',Z.fn('func (s *fseDecoder) readNCount('),Z.fn('func (s *fseDecoder) buildDtable('))
Z.write('bytereader.go',Z.decl('type byteReader struct'),*(Z.fn(x) for x in CONTRACTS if 'byteReader)' in x))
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
('''		ctx := decompress1xContext{
			pbr:      &br,
			out:      &dst[0],
			outCap:   maxDecodedSize,
			peekBits: uint8((64 - d.actualTableLog) & 63), // see: bitReaderShifted.peekBitsFast()
			tbl:      &d.dt.single[0],
			ilowest:  &src[0],
			ip:       &br.in[br.off],
		}
''','',ASM),
('		decoded = ctx.decoded\n','',ASM),
('			decompress1x_4b_main_loop_asm(&ctx)\n','			decoded = d.decompress1x_4b_main_loop_asm(&br, dst)\n',ASM),
('			decompress1x_8b_main_loop_asm(&ctx)\n','			decoded = d.decompress1x_8b_main_loop_asm(&br, dst)\n',ASM),
('			decompress1x_main_loop_asm(&ctx)\n','			decoded = d.decompress1x_main_loop_asm(&br, dst)\n',ASM),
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
('''		ctx := decompress4xContext{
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
''','',ASM),
('			decompress4x_4b_main_loop_asm(&ctx)\n','			decoded = d.decompress4x_4b_main_loop_asm(br, dst, dstEvery, limit, src)\n',ASM),
('			decompress4x_8b_main_loop_asm(&ctx)\n','			decoded = d.decompress4x_8b_main_loop_asm(br, dst, dstEvery, limit, src)\n',ASM),
('			decompress4x_main_loop_asm(&ctx)\n','			decoded = d.decompress4x_main_loop_asm(br, dst, dstEvery, limit, src)\n',ASM),
('		out = out[decoded/4:]\n','		base = decoded / 4\n',OUT),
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
'func highBit32(':'''requires val != 0 && val < 256
ensures log2(val, n)''',
B+'init(':'''requires b != nil && len(in) < 1<<48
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
HCONTRACTS[DEC4]='''requires d != nil && valid(*d) && codes(*d) && len(dst) < 1<<48 && len(src) < 1<<48
ensures result1 == nil && (len(old(dst)) >= fallback8BitSize || d.actualTableLog > 8) ==> len(result0) == len(old(dst)) && decodes4(*d, src, result0)
ensures result1 != nil && (len(old(dst)) >= fallback8BitSize || d.actualTableLog > 8) ==> nothing4(*d, src, old(dst))'''
HCONTRACTS[DEC]='''requires d != nil && valid(*d) && 0 <= room && room < 1<<48 && len(src) < 1<<48
ensures result1 == nil ==> len(result0) <= room && decodes(*d, src, result0)
ensures result1 != nil ==> bad(src) || nothing(*d, src, room)'''
H=Package('huffgo','huff0',['bitreader.go','huff0.go','decompress.go','decompress_asm.go'],HCUTS,HLOOPS,HCONTRACTS)
H.write('bitreader.go','import (\n\t"errors"\n\t"fmt"\n\t"io"\n\t"math/bits"\n\t"slices"\n)\n',H.decl('type bitReaderShifted struct'),*(H.fn(x) for x in HCONTRACTS if x not in (DEC,DEC4)))
H.write('decompress.go','import (\n\t"errors"\n\t"fmt"\n\t"slices"\n)\n','const (\n'+'\n'.join(map(H.const,['tableLogMax','fallback8BitSize','fastSymbols','fast8bSymbols','fast4bSymbols']))+'\n)\n\nvar '+H.find(r'^\t(ErrMaxDecodedSizeExceeded = .*)$','ErrMaxDecodedSizeExceeded').group(1)+'\n',
 H.decl('type dTable struct'),H.decl('type dEntrySingle struct'),H.decl('type Decoder struct'),H.fn(DEC),H.fn(DEC4))
H.done()
