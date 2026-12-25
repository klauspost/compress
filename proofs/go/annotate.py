#!/usr/bin/env python3
"""Writes zstdgo/{fse,bytereader}.go: zstd's own readNCount and buildDtable, with contracts and loop invariants as comments.

The code is copied from zstd/ by name, so it can't fall behind. CUTS lists every piece of it that is left out or changed. An anchor that
zstd no longer has stops the script."""
import glob,os,re,subprocess,sys
HERE=os.path.dirname(os.path.abspath(__file__))
ZSTD=sys.argv[1]; OUT=os.path.join(HERE,'zstdgo')
src={f:open(f).read() for f in sorted(glob.glob(ZSTD+'/*.go')) if not f.endswith('_test.go')}
def die(*a): print('FAIL: annotate.py:',*a); sys.exit(1)
def find(rx,what):
    m=[x for s in src.values() for x in re.finditer(rx,s,re.M)]
    if len({x.group(0) for x in m})!=1: die('zstd has',len(m),'of',what)
    return m[0]
def const(n): return '\t'+find(r'^(?:const|\t)\s*('+n+r'\s+(?:tableIndex\s+)?= .*)$','the constant '+n).group(1)
def line(p): return find('^'+p+'.*$',p).group(0)
def decl(p):
    """A declaration with a body, and its doc comment."""
    return find(r'^(?://.*\n)*'+re.escape(p)+r'(?:.*\{\n(?:.*\n)*?\}|.*)$',p).group(0)+'\n'

# (a piece of zstd's code, what stands in its place, why)
CUTS=[
('	return s.buildDtable(&symbolExtX[t])\n','	return nil\n',"go2lean has no address of an element of a package's variable: readAndBuild makes this call, and gets the address as a parameter"),
]
# (a line of zstd's code, which of the lines like it, the comments before it)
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
used=set()
def lean(s,ind=''): return ''.join(f'{ind}//lean:{l}\n' for l in s.split('\n'))
def fn(p):
    t=decl(p)
    for a,b,_ in CUTS:
        if t.count(a)==1: t=t.replace(a,b); used.add(a)
    for a,c in LOOPS:
        if t.count(a+'\n')==1: t=t.replace(a+'\n',lean(c,re.match(r'\t*',a).group(0))+a+'\n'); used.add(a)
    if p in CONTRACTS:
        i=t.index(p); t=t[:i]+('//\n' if i else '')+lean(CONTRACTS[p])+t[i:]
    return t
head='// Made by annotate.py from zstd. Do not edit.\n\n'
consts=['tablelogAbsoluteMax','maxMemoryUsage','maxTableLog','maxTablesize','minTablelog','maxSymbolValue','debug','debugAsserts','tableLiteralLengths','tableOffsets','tableMatchLengths',
 'maxLiteralLengthSymbol','maxOffsetLengthSymbol','maxMatchLengthSymbol']
fse=(head+'package zstdgo\n\nimport (\n\t"errors"\n\t"fmt"\n)\n\n'+line('type tableIndex')+'\n\nconst (\n'+'\n'.join(map(const,consts))+'\n)\n\nvar '+find(r'^\t(maxTableSymbol = .*)$','maxTableSymbol').group(1)
 +'\n\n'+'\n'.join([decl('type fseDecoder struct'),line('type decSymbol')+'\n',fn('func (d decSymbol) addBits('),line('type symbolExt')+'\n',fn('func (s *fseDecoder) readNCount('),fn('func (s *fseDecoder) buildDtable(')]))
br=head+'package zstdgo\n\n'+'\n'.join([decl('type byteReader struct')]+[fn(p) for p in CONTRACTS if 'byteReader)' in p])
for a in [c[0] for c in CUTS]+[l[0] for l in LOOPS]:
    if a not in used: die('zstd no longer has this, or has it twice:\n'+a)
for n,t in(('fse.go',fse),('bytereader.go',br)): open(os.path.join(OUT,n),"w").write(subprocess.run(["gofmt"],input=t,capture_output=True,text=True,check=True).stdout)
if '-v' in sys.argv:
    for a,b,w in CUTS: print('left out:',w)
