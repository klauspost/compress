# Compares a proved listing with the machine code that Go linked. Both are walked together from the first instruction after the
# prologue, and the bytes of every instruction, the condition and target of every branch, and every return have to agree. Then come the
# blocks that asm.py calls unreached, in their order, each from the first instruction that is left. What is linked and still not reached
# is an error. Dump.lean prints the listings: "L" starts a label, "i" is an instruction, "g" one that uses the address of a variable of
# Go's, and the rest are jumps. For a function with a frame of 128 bytes or more, Go adds a check that the stack has room, which calls the
# runtime to make it grow. It is compared with what it should be, and is not in the proofs.
import re,struct
class Mismatch(Exception): pass

def listing(text):
    B={}
    for l in text.split('\n'):
        k,_,r=l.strip().partition(' ')
        if k=='L': B[r]=cur=[]
        elif k: cur.append((k,bytes(map(int,r.split())) if k=='i' else r))
    return B

def linked(path):
    """The symbols of an executable for Linux: the address and the bytes of each, or no bytes if the file has none for it."""
    f=open(path,'rb').read(); off,n=struct.unpack_from('<40xQ12xH',f)
    S=[struct.unpack_from('<IIQQQQIIQQ',f,off+64*i) for i in range(n)]   # name, type, flags, address, offset, size, link
    tab=next(s for s in S if s[1]==2); names=S[tab[6]][4]; r={}
    for name,_,_,sec,a,size in struct.iter_unpack('<IBBHQQ',f[tab[4]:tab[4]+tab[5]]):
        s=S[sec] if 0<sec<n else None; at=s and s[4]+a-s[3]
        r[f[names+name:f.index(0,names+name)].decode()]=a,f[at:at+size] if s and s[1]==1 else b''
    return r

i32=lambda b:int.from_bytes(b,'little',signed=True)
sx=lambda v,b:v-(v>>(b-1)<<b)
words=lambda *ws:[w.to_bytes(4,'little') for w in ws]
class Arm64:
    NOPS=words(0xd503201f)
    PAD=words(0)[0]   # UDF #0, which faults: Go fills up to the next function with it
    # What Go adds for a frame that makes the stack grow by n bytes, which has the return address and the frame pointer too.
    # str x30,[sp,#-n]!; stur x29,[sp,#-8]; sub x29,sp,#8, and before ret, add x29,sp,#n-8; add sp,sp,#n.
    n=staticmethod(lambda frame:(frame+16+15)//16*16)
    @classmethod
    def pro(s,frame):
        if not (n:=s.n(frame))<256: raise Mismatch('a larger frame, which Go sets up in another way',frame)
        return words(0xf80003e0|(512-n)<<12|0xc00|30,0xf81f83fd,0xd10023fd) if frame else []
    @classmethod
    def epi(s,frame): n=s.n(frame); return (words(0x910003fd|(n-8)<<10,0x910003ff|n<<10) if frame else [])+words(0xd65f03c0)
    # ldr x16,[x28,#16]; sub x17,sp,#n-128; cmp x17,x16; b.ls to mov x3,x30, and then the call.
    @classmethod
    def room(s,frame): return words(0xf9400b90,0xd10003f1|(s.n(frame)-128)<<10,0xeb10023f),'9',words(0xaa1e03e3)
    @staticmethod
    def spellings(p): return [p]
    @staticmethod
    def branch(c):
        """The kind of jump that c starts with, its condition, where it goes from its start, and its length."""
        w=int.from_bytes(c[:4],'little')
        if w>>24==0x54 and not w&16: return 'jcc',str(w&15),4*sx(w>>5&0x7ffff,19),4
        if w>>24&0x7f==0x36: return 'jcc',f'tbz:{w&31}:{w>>31<<5|w>>19&31}',4*sx(w>>5&0x3fff,14),4
        if w>>24==0xb5: return 'jcc',f'cbnz:{w&31}',4*sx(w>>5&0x7ffff,19),4
        if w>>26 in(5,0x25): return 'jmp' if w>>26==5 else 'call',None,4*sx(w&0x3ffffff,26),4
    @staticmethod
    def sym(op,r,a,to,c):
        """The length of the instructions at address a, if they are op with register r and what is at the address to, or None:
        adrp x27, and add x27,x27,#o, or ldr xr,[x27,#o]."""
        w,v=(int.from_bytes(c[i:i+4],'little') for i in(0,4)); o=to&4095
        if w&0x9f00001f==0x9000001b and ((a>>12)+sx((w>>5&0x7ffff)<<2|w>>29&3,21))<<12==to-o and to%8==0 and v==(0x9100037b|o<<10 if op=='adr' else 0xf9400360|o//8<<10|r): return 8

class Amd64:
    # As Go's assembler pads.
    NOPS=[bytes.fromhex(x) for x in('90','6690','0f1f00','0f1f4000','0f1f440000','660f1f440000','0f1f8000000000','0f1f840000000000','660f1f840000000000')]
    PAD=None
    # push rbp; mov rbp,rsp; sub rsp,n, and add rsp,n; pop rbp; ret. -128 has a shorter encoding than 128.
    move=staticmethod(lambda op,neg,n:bytes([0x48,0x83,neg,0x80] if n==128 else [0x48,0x83,op,n]))
    @classmethod
    def pro(s,n):
        if n>128: raise Mismatch('a larger frame, which Go sets up in another way',n)
        return [b'\x55',b'\x48\x89\xe5',s.move(0xec,0xc4,n)] if n else []
    @classmethod
    def epi(s,n): return ([s.move(0xc4,0xec,n),b'\x5d'] if n else [])+[b'\xc3']
    # mov r14,fs:-8; lea r12,[rsp+120-n]; cmp r12,[r14+16]; jbe to the call.
    @staticmethod
    def room(n): return [bytes.fromhex('644c8b3425f8ffffff'),b'\x4c\x8d\x64\x24'+(120-n).to_bytes(1,'little',signed=True),bytes.fromhex('4d3b6610')],'6',[]
    @staticmethod
    def spellings(p):
        """The proved instruction p, and what Go's assembler has in its place. MOVBQZX and MOVWQZX have a REX.W, to say that the register has 64
        bits, and p clears its upper half anyway. A MOVQ of a constant below 2^31 is one to the lower half, which clears the upper one.
        A MOVBLZX from AH, CH, DH or BH has one spelling: with a REX prefix, the same bytes read SPL, BPL, SIL or DIL."""
        if p[:2]==b'\x0f\xb6' and p[2]>=0xc0 and p[2]&4: return [p]
        if m:=re.fullmatch(rb'([\x40-\x4f]?)(\x0f[\xb6\xb7].*)',p,re.S): return [p,bytes([(m[1] or b'\x40')[0]|8])+m[2]]
        if m:=re.fullmatch(rb'([\x48\x49])\xc7([\xc0-\xc7])(...[\x00-\x7f])',p,re.S): return [p,b'\x41'[:m[1][0]&1]+bytes([m[2][0]-8])+m[3]]
        return [p]
    @staticmethod
    def branch(c):
        if 0x70<=c[0]<0x80: return 'jcc',str(c[0]&15),2+i32(c[1:2]),2
        if c[0]==0x0f and 0x80<=c[1]<0x90: return 'jcc',str(c[1]&15),6+i32(c[2:6]),6
        if c[0]==0xeb: return 'jmp',None,2+i32(c[1:2]),2
        if c[0] in(0xe9,0xe8): return 'jmp' if c[0]==0xe9 else 'call',None,5+i32(c[1:5]),5
    @staticmethod
    def sym(op,r,a,to,c):
        """As for arm64: op r,[rip+...], with REX.W."""
        h=bytes([0x48|r>>3<<2,*dict(mov=[0x8b],add=[0x03],imul=[0x0f,0xaf])[op],(r&7)<<3|5]); n=len(h)+4
        if c.startswith(h) and a+n+i32(c[n-4:n])==to: return n

def match(A,B,symbols,pkg,fn,frame):
    """Returns the numbers of labels and of instructions that agree, or raises Mismatch."""
    base,code=symbols[f'{pkg}.{fn}.abi0']; used={}
    def nop(a): return max((len(x) for x in A.NOPS if code.startswith(x,a)),default=0)
    def pad(a): return 4 if A.PAD and code.startswith(A.PAD,a) else 0
    def bad(what,a,*x): raise Mismatch(what,hex(base+a),code[a:a+16].hex(),*x)
    def take(a,n):
        if a+n>len(code): bad('past the end',a)
        used[a]=n; return a+n
    def branch(a): return A.branch(code[a:a+8]+bytes(8)) or (None,)*4
    def whole(a,ps,what):
        for p in ps:
            if not code.startswith(p,a): bad(what,a,p.hex())
            a=take(a,len(p))
        return a
    def jump(a,kind,cond=None):
        k,c,d,n=branch(a)
        if (k,c)!=(kind,cond): bad(f'{kind} {cond}',a)
        take(a,n); return a+d,a+n
    a=0
    if frame>=128:
        ps,cond,link=A.room(frame); b,a=jump(whole(0,ps,'stack check'),'jcc',cond); t,b=jump(whole(b,link,'stack growth'),'call')
        if base+t not in[symbols[s][0] for s in('runtime.morestack_noctxt.abi0','runtime.morestack_noctxt') if s in symbols] or jump(b,'jmp')[0]!=0: bad('stack growth',b)
    seen=set(); silent={}; work=[('entry',whole(a,A.pro(frame),'prologue'))]
    dead=[l for l in B if l.startswith('unreached_') and B[l]]
    while work or dead:
        if not work:
            a=0
            while a<len(code) and (n:=used.get(a) or nop(a)): a+=n
            work=[(dead.pop(0),a)]
        l,a=work.pop()
        if (l,a) in seen: continue
        seen.add((l,a)); start=a
        for k,r in B[l]:
            while n:=nop(a): a=take(a,n)
            if not 0<=a<len(code): raise Mismatch(l,'past the end')
            if k=='jcc': c,t=r.split(); b,a=jump(a,k,c); work.append((t,b))
            elif k=='jmp':
                b=jump(a,k)[0] if branch(a)[0]==k else a; work.append((r,b))
                if a==b==start: silent[l,a]=r   # Go left out the jump, and nothing is before it
                break
            elif k=='ret': whole(a,A.epi(frame),k); break
            elif k=='g':
                op,x,o,t=r.split(); n=A.sym(op,int(t),base+a,symbols[f'{pkg}.{x}'][0]+int(o),code[a:a+8]+bytes(8))
                if not n: bad(r,a)
                a=take(a,n)
            elif k=='i':
                p=next((p for p in A.spellings(r) if code.startswith(p,a)),None)
                if not p: bad(l,a,r.hex())
                a=take(a,len(p))
            else: raise Mismatch(l,k,r)
        else: raise Mismatch(l,'the listing runs off its end')
    for l,a in silent:
        n=0
        while (l,a) in silent:
            l=silent[l,a]; n+=1
            if n>len(B): raise Mismatch(l,'the listing loops here, and the code does not')
    a,n=0,0
    while a<len(code):
        if a not in used and not nop(a) and not pad(a): bad('linked but not proved',a)
        n+=a in used; a+=used.get(a) or nop(a) or pad(a)
    if n!=len(used): raise Mismatch('two ways to read the same bytes')
    left={l for l in B if B[l]}-{l for l,_ in seen}
    if left: raise Mismatch('proved but not linked',sorted(left))
    return len(B),len(used)
