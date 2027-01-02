"""Reads functions from the .s files for amd64 and arm64, and says their instructions in the steps of Zstd/Machine.lean, one
for each instruction. Refuses what it does not know. gen.py prints the listings with it."""
import re

def slot(m):
    """The slots of amd64 are F0 to F11. On arm64 avo has three, F8 to F10, by the offsets 24, 32 and 96."""
    return f'F{int(m[1] or 0)//8 if m[2]=="SP" else {24:8,32:9,96:10}[int(m[1])]}'
def source(path):
    """The lines of a file, without comments, with its macros put in: `#define` with and without arguments, as Go's assembler does it."""
    M={}; out=[]
    text=re.sub(r'\\[ \t]*\n','\x00',re.sub(r'[ \t]*//.*','',open(path).read()))
    def expand(t,M):
        def f(m):
            n=m[0]
            if n not in M: return n
            a,b=M[n]
            return n if a is not None else expand(b,{k:v for k,v in M.items() if k!=n})
        for n,(a,b) in M.items():
            if a is None: continue
            def g(m):
                v=[x.strip() for x in m[1].split(',')] if a else []; assert len(v)==len(a),m[0]
                return expand(re.sub(r'\w+',lambda q:'\x01'+dict(zip(a,v)).get(q[0],q[0]),b).replace('\x01',''),{k:v for k,v in M.items() if k!=n})
            t=re.sub(rf'\b{n}\(([^()]*)\)',g,t)
        return re.sub(r'(?<![\w·])\w+',f,t)
    for l in text.split('\n'):
        m=re.match(r'\s*#define\s+(\w+)(?:\(([^)]*)\))?(.*)',l,re.S)
        if m: M[m[1]]=(None if m[2] is None else [x.strip() for x in m[2].split(',') if x.strip()],m[3].strip())
        else: out+=re.split(r'[\x00;]',l if l.startswith('TEXT') else expand(l,M))
    return [l.strip() for l in out]
def parse(path,fn):
    """The blocks of the function `fn`, by label."""
    B={}; cur=None; on=False
    for l in source(path):
        if l.startswith('TEXT'):
            if on: break
            on=bool(re.match(rf'TEXT ·{fn}\(SB\)',l))
            if on: B['entry']=cur=[]
            continue
        if not on or not l or l.startswith('#') or l.startswith('PCALIGN'): continue
        if l.endswith(':'):
            n=l[:-1]; assert n not in B,n
            cur.append(('JMP',[n])); B[n]=cur=[]
        else:
            o,_,a=l.partition(' ')
            # A slot of the stack frame is a register of the proof's machine.
            a=[re.sub(r'^(\d*)\((R?SP)\)$',slot,x.strip()) for x in re.split(r',(?![^(]*\))',a)] if a else []
            # Code behind a jump and without a label is never reached. It is printed, so that match.py can compare it too.
            if cur and cur[-1][0] in('JMP','RET'): B[f'unreached_{sum(l.startswith("unreached_") for l in B)+1}']=cur=[]
            cur.append((o,a))
    assert B,(path,fn)
    for b in B.values():
        for k,(o,a) in enumerate(b):
            if o in('JMP','RET'): del b[k+1:]; break
        else: assert 0,('runs off its end',b)
    return B

def num(o):
    # The only sums that are known are like $64-31.
    m=re.fullmatch(r'\$?(\w+)-(\w+)|\$([-+]?\w+)',o); assert m,o
    return (int(m[3],0) if m[3] else int(m[1],0)-int(m[2],0))%2**64
def disp(d): d=int(d or 0); return f'{max(d,0)}, {max(-d,0)}'
mem=lambda o:'(' in o and '(SB)' not in o
def glob(o):
    """The offset in the variable of Go's that a function names, whose name is in Core.lean."""
    m=re.fullmatch(r'·\w+(?:\+(\d+))?\(SB\)',o); return int(m[1] or 0) if m else None
pair=lambda o:[x.strip() for x in o.strip('()').split(',')]

class Asm:
    """`args` are the names of the arguments, 8 bytes each, and of the result. `points` says which region a pointer leads to: `points['ctx']`
    is that of the argument ctx, and `points['k0+16']` that of the pointer at 16 bytes in region k0."""
    def __init__(s,args,ret,points):
        s.names=args; s.arg={f'{n}+{8*i}(FP)':(i,n) for i,n in enumerate(args)}; s.ret=f'{ret}+{8*len(args)}(FP)'; s.points=points
    def reg(s,o): return '.'+s.N[o]
    def src(s,o): return f'(.i {num(o)})' if o[0]=='$' else f'(.r {s.reg(o)})'
    def adr(s,o,g,k=None):
        """An address, in the region that its base points to."""
        b,x,sc,d=s.split(o); k=k or g.get(b); assert k,('which region?',o)
        return f'⟨.{k}, {s.reg(b)}, {"some "+s.reg(x) if x else "none"}, {disp(d)}, .x{sc}⟩'
    def step(s,o,a,g):
        """The step, and what the register that it writes then points to."""
        r=s.ins(o,a,g); d=a[-1] if a else None; to={}
        if o=='LDP' and a[0] in s.arg:
            i=s.arg[a[0]][0]; return r,{x:s.points.get(n) for x,n in zip(pair(a[1]),s.names[i:i+2])}
        if o.startswith('LDP'): return r,dict.fromkeys(pair(a[1]))
        if o in s.LOADS and a[0] in s.arg: to[d]=s.points.get(s.arg[a[0]][1])
        elif o in s.LOADS and mem(a[0]) and d in s.N:
            b,x,_,k=s.split(a[0]); to[d]=None if x else s.points.get(f'{g.get(b)}+{int(k or 0)}')
        elif d in s.N and o not in s.QUIET: to[d]=next((k for k in(g.get(x) for x in s.reads(o,a)) if k),None) if o in s.MOVES else None
        return r,to
    def lines(s,B):
        """The blocks as lines of Lean."""
        work=[l for l in B if l.startswith('unreached_')]+['entry']; at={l:{} for l in work}; out={}
        while work:
            l=work.pop(); g=dict(at[l]); r=[]
            def go(t):
                # Where paths meet, a register points somewhere only if it does on each.
                if t not in at: at[t]=dict(g); work.append(t)
                else:
                    n={x:k for x,k in at[t].items() if g.get(x)==k}
                    if n!=at[t]: at[t]=n; work.append(t)
            for n,(o,a) in enumerate(B[l]):
                # Arm counts trailing zeros with two instructions.
                if o=='RBIT': assert B[l][n+1]==('CLZ',[a[1]]*2),B[l][n+1]; o='CTZ'
                elif o=='CLZ' and n and B[l][n-1][0]=='RBIT': continue
                # Only the subtraction before a branch has flags that matter.
                if o in('SUBQ','DECQ') and B[l][n+1][0] in s.C: o+='+flags'
                if o=='JMP': r.append(f'.jmp .{a[0]}'); go(a[0])
                elif o=='RET': r.append('.ret')
                elif o in s.C: r.append(f'.jcc .{s.C[o]} .{a[0]}'); go(a[0])
                elif o=='TBZ': r.append(f'.jcc (.bit0 {s.reg(a[1])} {num(a[0])}) .{a[2]}'); go(a[2])
                elif o=='CBNZ': r.append(f'.jcc (.nz {s.reg(a[0])}) .{a[1]}'); go(a[1])
                else:
                    i,to=s.step(o,a,g); r.append(f'.i ({i})')
                    for x,k in to.items(): g.pop(x,None); g|={x:k} if k else {}
            out[l]=r
        assert set(out)==set(B),('never reached',set(B)-set(out))
        return out

class Amd64(Asm):
    N={r:r.lower() for r in('AX','BX','CX','DX','SI','DI','R8','R9','R10','R11','R12','R13','R14','R15')}|{'AL':'ax','BL':'bx','CL':'cx','DL':'dx','BP':'bp','X0':'v0','X1':'v1'}|{f'F{i}':f'f{i}' for i in range(12)}
    C=dict(JE='e',JEQ='e',JZ='e',JNE='ne',JNZ='ne',JB='b',JCS='b',JAE='ae',JCC='ae',JA='a',JHI='a',JBE='be',JLS='be',JL='lt',JLT='lt',JGE='ge',JG='gt',JLE='le',JS='s',JNS='ns')
    LOADS=('MOVQ',); MOVES=('MOVQ','LEAQ','ADDQ','SUBQ','INCQ','DECQ','SUBQ+flags'); QUIET=('CMPQ','CMPW','TESTQ')
    def split(s,o):
        m=re.fullmatch(r'\+?(-?\d+)?\((\w+)\)(?:\((\w+)\*([1248])\))?',o); assert m,o
        return m[2],m[3],m[4] or 1,m[1]
    def reads(s,o,a):
        if o=='LEAQ': b,x,_,_=s.split(a[0]); return [b,x]
        return a[:1] if o=='MOVQ' else a[::-1]
    def ins(s,o,a,g):
        reg,src=s.reg,s.src; adr=lambda x:s.adr(x,g)
        if a and (k:=glob(a[0])) is not None: return f'.{dict(MOVQ="glob",ADDQ="addg",IMULQ="mulg")[o]} {reg(a[1])} {k}'
        if o=='SUBQ' and a[0] in s.arg: return f'.suba {reg(a[1])} {s.arg[a[0]][0]}'
        if o=='ROLQ' and a[0]!='CL': return f'.rol {reg(a[1])} {reg(a[1])} {num(a[0])}'
        if o=='IMULQ': return f'.mul {reg(a[1])} {reg(a[1])} {src(a[0])}'
        if o=='MOVQ':
            if a[0] in s.arg: return f'.arg {reg(a[1])} {s.arg[a[0]][0]}'
            if a[1]==s.ret: return f'.ret {src(a[0])}'
            if mem(a[0]): return f'.ld 8 {reg(a[1])} {adr(a[0])}'
            if mem(a[1]): return f'.st 8 {adr(a[1])} {reg(a[0])}'
            return f'.mov {reg(a[1])} {src(a[0])}'
        if o in('MOVBQZX','MOVWQZX') and mem(a[0]): return f'.ld {dict(B=1,W=2)[o[3]]} {reg(a[1])} {adr(a[0])}'
        if o=='MOVL' and mem(a[0]): return f'.ld 4 {reg(a[1])} {adr(a[0])}'
        if o=='MOVWQSX' and mem(a[0]): return f'.ldsw {reg(a[1])} {adr(a[0])}'
        if o in('MOVB','MOVW','MOVL') and mem(a[1]) and a[1]!=s.ret: return f'.st {dict(B=1,W=2,L=4)[o[3]]} {adr(a[1])} {reg(a[0])}'
        if o=='MOVBLZX' and a[0]=='AH': return f'.ubfx {reg(a[1])} .ax 8 8'
        if o in('MOVBQZX','MOVBLZX'): return f'.ubfx {reg(a[1])} {reg(a[0])} 0 8'
        if o=='MOVB' and a[1]==s.ret: return f'.retb {src(a[0])}'
        if o=='MOVB': return f'.ld8 {reg(a[1])} {adr(a[0])}'
        if o=='MOVUPS': return f'.ld 16 {reg(a[1])} {adr(a[0])}' if mem(a[0]) else f'.st 16 {adr(a[1])} {reg(a[0])}'
        if o=='PREFETCHT0': return f'.prefetch {s.adr(a[0],g,"k0")}'
        if o=='ADDQ' and mem(a[1]): return f'.addst {adr(a[1])} {reg(a[0])}'
        if o in('SUBQ','SUBQ+flags') and mem(a[1]): return f'.subst {adr(a[1])} {reg(a[0])}'
        if o=='ADDQ' and mem(a[0]): return f'.addm {reg(a[1])} {adr(a[0])}'
        if o=='CMPQ' and mem(a[0]): return f'.cmpm {adr(a[0])} {num(a[1])}'
        if o=='DECQ+flags': return f'.decs {reg(a[0])}'
        if o=='NEGQ': return f'.neg {reg(a[0])} {reg(a[0])}'
        if o=='ROLQ' and a[0]=='CL': return f'.rolv {reg(a[1])} {reg(a[1])} .cx'
        if o=='BEXTRQ': return f'.bextr {reg(a[2])} {reg(a[1])} {reg(a[0])}'
        # The region of an address that is only computed makes no difference.
        if o=='LEAQ': return f'.lea {reg(a[1])} {s.adr(a[0],g,"k0")}'
        if o=='SUBQ' and mem(a[0]): return f'.subm {reg(a[1])} {adr(a[0])}'
        if o=='SUBQ+flags': return f'.subs {reg(a[1])} {reg(a[1])} {src(a[0])}'
        if o in('ADDQ','SUBQ','ORQ','ANDQ'): return f'.{o[:-1].lower()} {reg(a[1])} {reg(a[1])} {src(a[0])}'
        if o=='XORQ': return f'.zero {reg(a[1])}' if a[0]==a[1] else f'.xor {reg(a[1])} {reg(a[1])} {src(a[0])}'
        if o in('INCQ','DECQ'): return f'.{o[:-1].lower()} {reg(a[0])}'
        if o in('SHLQ','SHRQ') and a[0]=='CL': return f'.{o[:-1].lower()}v {reg(a[1])} {reg(a[1])} .cx'
        if o in('SHLXQ','SHRXQ'): return f'.{o[:-1].lower()} {reg(a[2])} {reg(a[1])} {reg(a[0])}'
        if o.startswith('CMOVQ'): return f'.csel .{s.C["J"+o[5:]]} {reg(a[1])} {reg(a[0])} {reg(a[1])}'
        if o=='ADDL': return f'.add32 {reg(a[1])} {reg(a[1])} {reg(a[0])}'
        if o=='SHRL': return f'.shr32 {reg(a[1])} {reg(a[1])} {num(a[0])}'
        if o=='BZHIQ': return f'.bzhi {reg(a[2])} {reg(a[1])} {reg(a[0])}'
        if o=='IMUL3Q': return f'.mul {reg(a[2])} {reg(a[1])} {src(a[0])}'
        if o in('SHLQ','SHRQ'): return f'.{o[:-1].lower()} {reg(a[1])} {reg(a[1])} {num(a[0])}'
        if o=='TZCNTQ': return f'.ctz {reg(a[1])} {reg(a[0])}'
        if o in('BTSQ','BSRQ'): return f'.{o[:-1].lower()} {reg(a[1])} {reg(a[0])}'
        if o=='CMPQ': return f'.cmp {reg(a[0])} {src(a[1])}'
        if o=='CMPW': return f'.cmpw {reg(a[0])} {num(a[1])%2**16}'
        if o=='TESTQ' and a[0]==a[1]: return f'.tst {reg(a[0])}'
        assert 0,(o,a)

class Arm64(Asm):
    N={f'R{i}':r for i,r in zip((0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16),('ax','cx','dx','bx','si','di','r8','r9','r10','r11','r12','r13','r14','r15','t1','t2'))}|{'R4':'t3','R17':'t4'}|{f'R{19+i}':f'f{i}' for i in range(8)}|{'F0':'v0','F1':'v1','F8':'f8','F9':'f9','F10':'f10'}
    C=dict(BEQ='e',BNE='ne',BLO='b',BHS='ae',BHI='a',BLS='be',BLT='lt',BGE='ge',BGT='gt',BLE='le',BMI='s',BPL='ns')
    LOADS=('MOVD',); MOVES=('MOVD','ADD','SUB','SUBS'); QUIET=('CMP','TST')
    def split(s,o):
        m=re.fullmatch(r'(-?\d+)?\((R\d+)\)(?:\((R\d+)(?:<<([123]))?\))?',o); assert m and not(m[1] and m[3]),o
        return m[2],m[3],1<<int(m[4] or 0),m[1]
    def reads(s,o,a): return a[:1] if o=='MOVD' else (a+a[1:])[1::-1]
    def ins(s,o,a,g):
        reg,src=s.reg,s.src; adr=lambda x:s.adr(x,g)
        if len(a)==2 and o in('ADD','SUB','AND','ORR','EOR','LSL','LSR','MUL','ROR','BIC'): a=[a[0],a[1],a[1]]
        if o=='LDP':
            d,e=map(reg,pair(a[1]))
            if a[0] in s.arg: return f'.argp {d} {e} {s.arg[a[0]][0]}'
            return f'.globp {d} {e} {k}' if (k:=glob(a[0])) is not None else f'.ldp8 {d} {e} {adr(a[0])}'
        if o=='STP': d,e=map(reg,pair(a[0])); return f'.stp8 {adr(a[1])} {d} {e}'
        # A load that then moves its base on by as many bytes as it loads.
        if o in('LDP.P','MOVD.P','MOVWU.P','MOVHU.P'):
            b,x,_,d=s.split(a[0]); w=dict(LDP=16,MOVD=8,MOVWU=4,MOVHU=2)[o[:-2]]; assert x is None and int(d)==w and g.get(b),(o,a)
            return f'.ldpp {" ".join(map(reg,pair(a[1])))} .{g[b]} {reg(b)}' if w==16 else f'.ldi {w} {reg(a[1])} .{g[b]} {reg(b)}'
        if o=='MOVD' and (k:=glob(a[0])) is not None: return f'.glob {reg(a[1])} {k}'
        # What is moved down by k in a circle is moved up by 64-k.
        if o=='ROR': return f'.rol {reg(a[2])} {reg(a[1])} {64-num(a[0])}'
        if o=='EOR' and '@>' in a[0]: m,k=map(str.strip,a[0].split('@>')); return f'.xrol {reg(a[2])} {reg(a[1])} {reg(m)} {64-num("$"+k)}'
        if o=='EOR' and '>>' in a[0]: m,k=map(str.strip,a[0].split('>>')); return f'.xshr {reg(a[2])} {reg(a[1])} {reg(m)} {k}'
        if o=='MADD': return f'.madd {reg(a[3])} {reg(a[2])} {reg(a[0])} {reg(a[1])}'
        if o=='CSEL' and a[2]=='ZR': return f'.selz .{s.C["B"+a[0]]} {reg(a[3])} {reg(a[1])}'
        if o=='BIC' and a[0][0]=='$': return f'.and {reg(a[2])} {reg(a[1])} (.i {2**64-1-num(a[0])})'
        if o=='MOVD':
            if a[0] in s.arg: return f'.arg {reg(a[1])} {s.arg[a[0]][0]}'
            if a[1]==s.ret: return f'.ret {src(a[0])}'
            if mem(a[0]): return f'.ld 8 {reg(a[1])} {adr(a[0])}'
            if mem(a[1]): return f'.st 8 {adr(a[1])} {reg(a[0])}'
            return f'.mov {reg(a[1])} {src(a[0])}'
        if o in('MOVBU','MOVHU','MOVWU') and mem(a[0]): return f'.ld {dict(B=1,H=2,W=4)[o[3]]} {reg(a[1])} {adr(a[0])}'
        if o=='MOVH' and mem(a[0]): return f'.ldsw {reg(a[1])} {adr(a[0])}'
        if o in('MOVB','MOVH','MOVW') and mem(a[1]) and a[1]!=s.ret: return f'.st {dict(B=1,H=2,W=4)[o[3]]} {adr(a[1])} {reg(a[0])}'
        if o=='MOVBU': return f'.ubfx {reg(a[1])} {reg(a[0])} 0 8'
        if o=='MOVB' and a[1]==s.ret: return f'.retb {src(a[0])}'
        if o=='UBFX': return f'.ubfx {reg(a[3])} {reg(a[1])} {num(a[0])} {num(a[2])}'
        if o=='BFI' and (a[0],a[2])==('$0','$8'): return f'.mov8 {reg(a[3])} {reg(a[1])}'
        if o=='FMOVQ': return f'.ld 16 {reg(a[1])} {adr(a[0])}' if mem(a[0]) else f'.st 16 {adr(a[1])} {reg(a[0])}'
        if o=='FLDPQ': d,e=a[1].strip('()').split(','); return f'.ldp {reg(d)} {reg(e.strip())} {adr(a[0])}'
        if o=='FSTPQ': d,e=a[0].strip('()').split(','); return f'.stp {adr(a[1])} {reg(d)} {reg(e.strip())}'
        if o=='PRFM' and a[1]=='PLDL1KEEP': return f'.prefetch {s.adr(a[0],g,"k0")}'
        if o=='NEG': return f'.neg {reg(a[1])} {reg(a[0])}'
        if o=='ADD' and '<<' in a[0]: m,k=a[0].split('<<'); return f'.adds {reg(a[2])} {reg(a[1])} {reg(m)} {k}'
        if o in('ADD','SUB','AND','ORR','EOR'): return f'.{dict(ORR="or",EOR="xor").get(o,o.lower())} {reg(a[2])} {reg(a[1])} {src(a[0])}'
        if o in('LSL','LSR') and a[0][0]!='$': return f'.{dict(LSL="shlv",LSR="shrv")[o]} {reg(a[2])} {reg(a[1])} {reg(a[0])}'
        if o=='SUBS': return f'.subs {reg(a[2])} {reg(a[1])} {src(a[0])}'
        if o=='ADDW': return f'.add32 {reg(a[2])} {reg(a[1])} {reg(a[0])}'
        if o=='LSRW': return f'.shr32 {reg(a[2])} {reg(a[1])} {num(a[0])}'
        if o=='BIC': return f'.bic {reg(a[2])} {reg(a[1])} {reg(a[0])}'
        if o=='MUL': return f'.mul {reg(a[2])} {reg(a[1])} {src(a[0])}'
        if o=='CSEL': return f'.csel .{s.C["B"+a[0]]} {reg(a[3])} {reg(a[1])} {reg(a[2])}'
        if o in('LSL','LSR'): return f'.{dict(LSL="shl",LSR="shr")[o]} {reg(a[2])} {reg(a[1])} {num(a[0])}'
        if o=='CTZ': return f'.ctz {reg(a[1])} {reg(a[0])}'
        if o=='CLZ': return f'.clz {reg(a[1])} {reg(a[0])}'
        if o=='CMP': return f'.cmp {reg(a[1])} {src(a[0])}'
        if o=='TST' and a[0]==a[1]: return f'.tst {reg(a[0])}'
        assert 0,(o,a)
