# Compares a proved listing with the machine code that Go linked. Both are walked together from the first instruction after the
# prologue, and every instruction, branch condition, branch target and return has to agree. Then come the blocks that asm.py calls unreached,
# in their order, each from the first instruction that is left. What is linked and still not reached is reported, and is an error. A listing is printed by a
# Dump*.lean: "L" starts a label, "i" is an instruction, "g" one with an address in a variable of Go's, and the rest are jumps. For a function with a frame of 128
# bytes or more, Go adds a check that the stack has room, which calls the runtime to make it grow. It is compared with what it should be, and is not in the proofs.
import collections,os,re,subprocess,tempfile

def listing(text):
    B={}
    for l in text.splitlines():
        k,_,r=l.strip().partition(' ')
        if k=='L': B[r]=cur=[]
        elif k: cur.append((k,r.strip()))
    return B
def assemble(gas,objdump,src):
    with tempfile.TemporaryDirectory() as d:
        s,o=os.path.join(d,'a.s'),os.path.join(d,'a.o'); open(s,'w').write(src)
        subprocess.run([gas,'-o',o,s],check=True)
        return subprocess.run([objdump,'-d',o],capture_output=True,text=True,check=True).stdout
class Mismatch(Exception): pass

class Arm64:
    objdump='aarch64-linux-gnu-objdump'; NOP=0xd503201f
    @staticmethod
    def words(t): return {int(m[1],16):int(m[2],16) for m in re.finditer(r'^ +([0-9a-f]+):\t([0-9a-f]{8})',t,re.M)}
    def __init__(s,B,code,frame,syms):
        s.M=s.words(code); s.frame=frame; s.first=min(s.M); s.nx=lambda a:a+4; s.syms=syms
    def nop(s,a): return s.M.get(a)==s.NOP
    def pad(s,a): return s.M[a]==0   # UDF #0, which faults: Go fills up to the next function with it
    def seq(s,a,W,what):
        for w in W:
            if s.M.get(a)!=w: raise Mismatch(what,hex(a),hex(s.M.get(a,0)),hex(w))
            s.used.add(a); a+=4
        return a
    # What Go adds before the code, and in place of RET, for a frame that makes the stack grow by `n` bytes. It saves the return address and
    # the frame pointer: str x30,[sp,#-n]!; stur x29,[sp,#-8]; sub x29,sp,#8, and add x29,sp,#n-8; add sp,sp,#n; ret.
    n=property(lambda s:(s.frame+16+15)//16*16)
    def pro(s,a):
        if s.frame and not s.n<256: raise Mismatch('a larger frame, which Go sets up in another way',s.frame)
        if s.frame>=128:
            # ldr x16,[x28,#16]; sub x17,sp,#n-128; cmp x17,x16; b.ls to mov x3,x30; bl morestack_noctxt; b back to the start.
            a=s.seq(a,[0xf9400b90,0xd10003f1|(s.n-128)<<10,0xeb10023f],'stack check'); b=s.seq(s.jcc(a,'9'),[0xaa1e03e3],'stack growth'); w=s.M[b]
            if w>>26!=0x25 or b+4*s.sx(w&0x3ffffff,26)!=s.syms['runtime.morestack_noctxt']: raise Mismatch('stack growth',hex(b),hex(w))
            s.used.add(b)
            if s.jmp(b+4)!=s.first: raise Mismatch('stack growth',hex(b+4))
            a+=4
        return s.seq(a,[0xf80003e0|(512-s.n)<<12|0xc00|30,0xf81f83fd,0xd10023fd] if s.frame else [],'prologue')
    def epi(s,a): return s.seq(a,([0x910003fd|(s.n-8)<<10,0x910003ff|s.n<<10] if s.frame else [])+[0xd65f03c0],'ret')
    def ins(s,a,k,r):
        if k!='g': return s.seq(a,[int(x) for x in r.split()],r)
        # adrp x27, and add x27,x27,#o, or ldr xt,[x27,#o].
        x,o,*t=r.split(); to=s.syms[x]+int(o); w,v=s.M.get(a,0),s.M.get(a+4,0)
        page=((a>>12)+s.sx((w>>5&0x7ffff)<<2|w>>29&3,21))<<12
        if w&0x9f00001f!=0x9000001b or page!=to&~4095 or v!=(0xf9400360|(to&4095)//8<<10|int(t[0]) if t else 0x9100037b|(to&4095)<<10) or to%8: raise Mismatch(hex(a),hex(w),hex(v),r)
        s.used|={a,a+4}; return a+8
    @staticmethod
    def sx(v,b): return v-(1<<b) if v>>(b-1)&1 else v
    def jcc(s,a,c):
        w=s.M[a]; o,*r=c.split(':'); r=[int(x) for x in r]; b=19
        if o=='tbz': good=r[1]<64 and w&~(0x3fff<<5)==r[1]>>5<<31|0x36000000|(r[1]&31)<<19|r[0]; b=14
        elif o=='cbnz': good=w&~(0x7ffff<<5)==0xb5000000|r[0]
        else: good=w>>24==0x54 and w&31==int(o)
        if not good: raise Mismatch('branch',hex(a),hex(w),c)
        s.used.add(a); return a+4*s.sx(w>>5&(1<<b)-1,b)
    def jmp(s,a):
        w=s.M[a]
        if w>>26!=5: return a
        s.used.add(a); return a+4*s.sx(w&0x3ffffff,26)

class Amd64:
    """Verified Garbage prints Intel syntax, so GNU as assembles that, objdump reads it and Go's code, and the texts are compared."""
    objdump='objdump'; gas='as'
    r64={**{f'r{i}':f'r{i}d' for i in range(8,16)},**{'r'+x:'e'+x for x in('ax','bx','cx','dx','si','di')}}
    @staticmethod
    def dis(t): return re.findall(r'^ +([0-9a-f]+):\t(?:[0-9a-f]{2} )+ *(?:\t(.*))?$',t,re.M)
    clean=staticmethod(lambda t:re.sub(r'\s+',' ',re.sub(r'\s*(#|<).*','',t)).strip())
    def __init__(s,B,code,frame,syms):
        s.syms=syms; raw=[(int(a,16),t) for a,t in s.dis(code) if t]; s.M=dict(raw); s.frame=frame; s.first=raw[0][0]
        n=dict(zip([a for a,_ in raw],[a for a,_ in raw[1:]]+[None])); s.nx=n.__getitem__; s.eqv=collections.Counter()
        u=sorted({r for b in B.values() for k,r in b if k=='i'})
        d=[t for _,t in s.dis(assemble(s.gas,s.objdump,'.intel_syntax noprefix\n'+''.join(x+'\n' for x in u))) if t]; assert len(d)==len(u),(len(d),len(u))
        s.X=dict(zip(u,map(s.clean,d)))
    # data16 is a prefix, also of instructions that do something.
    def nop(s,a): return bool(re.fullmatch(r'(data16 )*(nop|(cs )?nop[wl] \S+|xchg %ax,%ax)',s.clean(s.M.get(a,''))))
    pad=lambda s,a:False
    def seq(s,a,W,what):
        for w in W:
            if s.clean(s.M[a])!=w: raise Mismatch(what,hex(a),s.M[a],w)
            s.used.add(a); a=s.nx(a)
        return a
    # What Go adds before the code, and in place of RET, for a frame.
    def pro(s,a):
        if s.frame>=128:
            a=s.seq(a,['mov %fs:0xfffffffffffffff8,%r14',f'lea {120-s.frame:#x}(%rsp),%r12','cmp 0x10(%r14),%r12'],'stack check'); b=s.jcc(a,'be')
            c=s.seq(b,[f'call {s.syms["runtime.morestack_noctxt"]:x}'],'stack growth')
            if s.jmp(c)!=s.first: raise Mismatch('stack growth',hex(c))
            a=s.nx(a)
        return s.seq(a,['push %rbp','mov %rsp,%rbp',s.move('sub','add')] if s.frame else [],'prologue')
    def epi(s,a): return s.seq(a,([s.move('add','sub'),'pop %rbp'] if s.frame else [])+['ret'],'ret')
    # -128 has a shorter encoding than 128.
    def move(s,o,n): return f'{n} $0xffffffffffffff80,%rsp' if s.frame==128 else f'{o} ${s.frame:#x},%rsp'
    def same(s,p,g):
        """Whether the proved `p` and Go's `g` are the same instruction. The spellings that Go picks are counted."""
        if p==g: return True
        def ok(w): s.eqv[w]+=1; return True
        m=re.fullmatch(r'movz([bw])q (.*),%(\w+)',g)
        if m and p==f'movz{m[1]}l {m[2]},%{s.r64[m[3]]}': return ok('movzx to 64 or 32 bits')
        a,b=(re.fullmatch(r'mov(?:abs)? \$(0x[0-9a-f]+),%(\w+)',x) for x in(p,g))
        if a and b:
            v=int(b[1],16)
            if b[2]==s.r64.get(a[2]) and int(a[1],16)==v<2**32: return ok('mov imm to 32-bit register')
            if a[2]==b[2] and int(a[1],16)==v: return ok('mov imm, movabs')
        m=re.fullmatch(r'(.*\()(%\w+),(%\w+),1(\).*)',g)
        if m and p==f'{m[1]}{m[3]},{m[2]},1{m[4]}': return ok('base and index swapped, scale 1')
        m=re.fullmatch(r'test (%\w+),(%\w+)',g)
        if m and p==f'test {m[2]},{m[1]}': return ok('test operands swapped')
        return False
    def ins(s,a,k,r):
        t=s.M[a]; c=s.clean(t)
        if k=='g':
            o,x,d,q=r.split(); m=re.fullmatch(r'(\w+) +0x[0-9a-f]+\(%rip\),%(\w+) +# ([0-9a-f]+) <.*>',t.strip())
            if not m or (m[1],m[2],int(m[3],16))!=(o,q,s.syms[x]+int(d)): raise Mismatch(hex(a),t,r)
            s.used.add(a); return s.nx(a)
        good=s.same(s.X[r],c)
        if not good: raise Mismatch(hex(a),t,r)
        s.used.add(a); return s.nx(a)
    def jcc(s,a,c):
        t=s.clean(s.M[a]).split()
        if t[0]!='j'+c: raise Mismatch('branch',hex(a),t,c)
        s.used.add(a); return int(t[1],16)
    def jmp(s,a):
        t=s.clean(s.M[a]).split()
        if t[0]!='jmp': return a
        s.used.add(a); return int(t[1],16)

def match(arch,B,code,frame,syms):
    """Returns the numbers of labels and of instructions that agree, or raises Mismatch."""
    A=arch(B,code,frame,syms); A.used=set(); seen=set(); silent={}; work=[('entry',A.pro(A.first))]
    dead=[l for l in B if l.startswith('unreached_') and B[l]]
    while work or dead:
        if not work: work=[(dead.pop(0),min((a for a in A.M if a not in A.used and not A.nop(a)),default=None))]
        l,a=work.pop()
        if (l,a) in seen: continue
        seen.add((l,a)); start=a
        for k,r in B[l]:
            while A.nop(a): A.used.add(a); a=A.nx(a)
            if a not in A.M: raise Mismatch(l,'past the end')
            if k=='jcc': c,t=r.split(); work.append((t,A.jcc(a,c))); a=A.nx(a)
            elif k=='jmp':
                b=A.jmp(a); work.append((r,b))
                if a==b==start: silent[l,a]=r   # Go left out the jump, and nothing is before it
                break
            elif k=='ret': A.epi(a); break
            else: a=A.ins(a,k,r)
        else: raise Mismatch(l,'the listing runs off its end')
    for l,a in silent:
        n=0
        while (l,a) in silent:
            l=silent[l,a]; n+=1
            if n>len(B): raise Mismatch(l,'the listing loops here, and the code does not')
    rest=[hex(a) for a in A.M if a not in A.used and not A.nop(a) and not A.pad(a)]
    if rest: raise Mismatch('linked but not proved',rest)
    left={l for l in B if B[l]}-{l for l,_ in seen}
    if left: raise Mismatch('proved but not linked',sorted(left))
    return len(B),len(A.used)
