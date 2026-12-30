"""Canonical paid arbitrary native search-program to bad CNF.
Actual historical two-work-tape transition semantics and native ER checker.
Finite fixtures use easy anchors, not an NP-machine hardness demonstration."""
from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'));import outer as Q
N=Q.N
sys.path.insert(0,str(C/'C2537_C2544/R2537'))
from native_prefix import parse_raw,check_er_native,encode_proof
s=(C/'C2641_C2648/A2646/cover_receipts.py').read_text();exec(s[s.index('class RUP:'):s.index('def producer(')])

def raw(F):return bytes(Q.mark(N.encode_formula([[(abs(x)-1,int(x>0)) for x in c] for c in F])))
def width(F):return max([abs(x) for c in F for x in c]+[0])
def sat(F,w):return Q.val(raw(F),Q.mark(w))
def frame(L):return sum(([1]*len(w)+[0]+list(w) for w in L),[])+[1]
def inp(m,w):return frame([[1]*m,list(w)+[1]])
def bitwidth(x):return max(1,x.bit_length())
def le(x,k):return [(x>>i)&1 for i in range(k)]
def actual(E,m,w,T):
    q,rs=N.parse(E,2)
    M=N.Machine(inp(m,w),2,q,lambda s,a,v:rs[N.scan_index(s,a,v)])
    M.run(T);return M.out if M.s==q else None

def paid_power(base,d,clocklen):
    # Exact compare against physically supplied unary clock, using capped
    # repeated squaring; never allocate anything of size base^d before pay.
    if min(base,d,clocklen)<0:return False
    cap=clocklen+1;a=min(cap,base);z=1
    while d:
        if d&1:z=min(cap,z*a)
        d//=2
        if d:a=min(cap,a*a)
    return z==clocklen

class Circuit:
    def __init__(self,F):
        self.F=[list(c) for c in F];self.n=width(F);self.inputn=self.n;self.ops=[];self.memo={}
        self.n+=1;self.one=self.n;self.F.append([self.one]);self.ops.append(('const',0,0))
    def bit(self,b):return self.one if b else -self.one
    def and_(self,a,b):
        if a==self.one:return b
        if b==self.one:return a
        if a==-self.one or b==-self.one or a==-b:return -self.one
        if a==b:return a
        key=tuple(sorted([a,b]))
        if key in self.memo:return self.memo[key]
        z=self.n+1;self.n=z;self.memo[key]=z;self.ops.append(('and',a,b));self.F.extend([[-z,a],[-z,b],[z,-a,-b]])
        return z
    def or_(self,a,b):return -self.and_(-a,-b)
    def AND(self,xs):
        z=self.one
        for x in xs:z=self.and_(z,x)
        return z
    def OR(self,xs):return -self.AND([-x for x in xs])
    def choose(self,sel,a,b):return self.or_(self.and_(sel,a),self.and_(-sel,b))
    def onehot(self,n,j):return [self.bit(i==j) for i in range(n)]
    def finish(self):return raw(self.F)
    def extension(self,w):
        a=list(w)
        def val(v):return a[abs(v)-1]^(v<0)
        for op,x,y in self.ops:a.append(1 if op=='const' else int(val(x) and val(y)))
        return a

def scan(C,head,cells,alphabet):return [C.OR([C.and_(h,cell[s]) for h,cell in zip(head,cells)]) for s in range(alphabet)]
def advance(C,head,action):
    n=len(head);out=[[] for _ in head]
    for i,h in enumerate(head):
        for a,v in enumerate(action):out[min(n-1,max(0,i+a-1))].append(C.and_(h,v))
    return [C.OR(z) for z in out]

def machine(C,E,m,T):
    # Real raw input `ConePack.encode [ones m, mark(w)]`; distinguish each
    # variable witness bit from constants rather than replacing its value.
    q,rs=N.parse(E,2);n=C.inputn
    # frame's own literal header delimiters are numeric 0/1; represent them
    # unambiguously by directly constructing fields with Circuit constants.
    f=[C.one]*m+[-C.one]+[C.one]*m + [C.one]*(n+1)+[-C.one]+list(range(1,n+1))+[C.one]+[C.one]
    assert len(f)==len(inp(m,[0]*n))
    states=C.onehot(q+2,0);ih=C.onehot(len(f)+2,0);heads=[C.onehot(T+1,0) for _ in range(2)]
    cells=[[C.onehot(3,0) for _ in range(T+1)] for _ in range(2)]
    out=[-C.one]*T;olen=C.onehot(T+1,0)
    ins=[C.onehot(4,0)]+[[-C.one,-v,v,-C.one] for v in f]+[C.onehot(4,3)]
    for stage in range(T):
        sa=scan(C,ih,ins,4);sb=[scan(C,heads[j],cells[j],3) for j in range(2)]
        en=[[] for _ in range(q+2)];act=[[[] for _ in range(3)] for _ in range(6)]
        # exact physical table row lookup; skip Boolean-identically-false conditions
        for s in range(q):
          if states[s]==-C.one:continue
          for a,b,c in product(range(4),range(3),range(3)):
            cond=C.AND([states[s],sa[a],sb[0][b],sb[1][c]])
            if cond==-C.one:continue
            r=rs[N.scan_index(s,a,(b,c))];en[r.dest].append(cond)
            for j,x in enumerate(r.actions):act[j][x].append(cond)
        for s in (q,q+1):
            en[s].append(states[s]);h=states[s]
            # literal terminal step is frozen. Hold input/work head, write
            # current scanned symbols (no change), no append.
            for j in range(2):
                for v in range(3):act[j][v].append(C.and_(h,sb[j][v]))
            for j in (2,3,4):act[j][1].append(h)
            act[5][0].append(h)
        states=[C.OR(a) for a in en];actions=[[C.OR(a) for a in row] for row in act]
        for j in range(2):
            cells[j]=[[C.choose(h,actions[j][v],old[v]) for v in range(3)] for h,old in zip(heads[j],cells[j])]
            heads[j]=advance(C,heads[j],actions[3+j])
        ih=advance(C,ih,actions[2]);emit=C.or_(actions[5][1],actions[5][2])
        out=[C.choose(C.and_(olen[i],emit),actions[5][2],o) for i,o in enumerate(out)]
        olen=advance(C,olen,[-C.one,-emit,emit])
    return states[q],olen,out

def valid_output(C,yes,L,w,anchors):
    sb=bitwidth(max(anchors));terms=[]
    for n,A in anchors.items():
        k=width(A);b=sb+k
        if b>len(w):continue
        check=[yes,L[b]]+[x if bit else -x for x,bit in zip(w[:sb],le(n,sb))]
        for c in A:check.append(C.OR([w[sb+abs(x)-1] if x>0 else -w[sb+abs(x)-1] for x in c]))
        terms.append(C.AND(check))
    return C.OR(terms)
def bad(F,E,m,d,clock,anchors):
    # Paid clock checked exactly and canonical compiler re-executed, no
    # receipt-supplied circuit or arbitrary exponents silently trusted.
    if d<1 or any(b not in (0,1) for b in E) or not N.parse(E,2) or not all(x==1 for x in clock):raise ValueError('code/clock')
    T=len(clock)
    if not paid_power(len(inp(m,[0]*width(F)))+2,d,T):raise ValueError('unpaid clock')
    C=Circuit(F);y,L,w=machine(C,E,m,T);v=valid_output(C,y,L,w,anchors);C.F.append([-v]);return C,C.finish(),y,L,w

def out_valid(w,anchors):
    if w is None:return False
    sb=bitwidth(max(anchors));n=sum(b<<i for i,b in enumerate(w[:sb]))
    return n in anchors and len(w)==sb+width(anchors[n]) and sat(anchors[n],w[sb:])

def verify(F,E,m,d,clock,anchors,receipt):
    try:return check_er_native(bad(F,E,m,d,clock,anchors)[1],receipt)
    except (ValueError,AssertionError,IndexError):return False

def decoder_table(m,n,flip=False,timeout=False):
    # Move to first genuine witness bit; emit scale1 then two copies of
    # that bit (the actual DP back-substitution in the fixture). Hold
    # input position, two work tapes remain blank. A different code may
    # flip the bit or time out; same canonical compiler handles both.
    target=2*m+1+n+2+1 # physical input heads 1-based; after both headers
    q=target+3;rs=[]
    for s,a,b,c in product(range(q),range(4),range(3),range(3)):
        if timeout:dest=s;im=1;emit=0
        elif s<target:dest=s+1;im=2;emit=0
        elif s==target:dest=s+1;im=1;emit=2 # scale index 1
        else:dest=s+1;im=1;emit=1+((a==2)^flip)
        rs.append(N.Row(dest,(b,c,im,1,1,emit)))
    return bytes(N.serialize(rs,q,2))

def unframe(w):
    w=list(w)
    if not w or w[-1]!=1 or any(x not in (0,1) for x in w):raise ValueError('frame')
    j=0;E=len(w)-1;out=[]
    while j<E:
        a=j
        while j<E and w[j]==1:j+=1
        if j>=E:raise ValueError('delimiter')
        k=j-a;j+=1
        if j+k>E:raise ValueError('field')
        out.append(w[j:j+k]);j+=k
    return out

def word_code(w):
    n=0
    for b in reversed(w):n=2*n+1+b
    return n

def word_at(n):
    w=[]
    while n:
        v=n-1;w.append(v%2);n=v//2
    return w

def routine_at(j):
    try:
        E,dw=unframe(word_at(j));return bytes(E),len(dw)+1
    except (ValueError,TypeError):return b'',1

def ordered_parse(F):
    a=Q.unmark(F)
    if a is None or len(a)%3:raise ValueError('raw')
    ts=[4*a[i]+2*a[i+1]+a[i+2] for i in range(0,len(a),3)];j=0;out=[]
    while j<len(ts):
        if ts[j]!=0:raise ValueError('open')
        j+=1;c=[]
        while j<len(ts) and ts[j]!=1:
            sg=ts[j];j+=1;k=j
            if sg not in (2,3):raise ValueError('sign')
            while j<len(ts) and ts[j]==4:j+=1
            if j==k or j>=len(ts) or ts[j]!=5:raise ValueError('name')
            c.append((j-k)*(1 if sg==2 else -1));j+=1
        if j>=len(ts):raise ValueError('close')
        j+=1;out.append(c)
    return out

def receipt(E,d,clock,p):
    i=word_code(frame([E,[1]*(d-1)]));return bytes(frame([le(i,bitwidth(i)),clock,p]))

def verify_indexed_bad(m,Fraw,packet,anchor_generator):
    # Receipt does not provide target anchors or source syntax; generate
    # those and reconstruct the actual historical routine index.
    try:
        iw,clock,p=unframe(packet)
        i=sum(x<<j for j,x in enumerate(iw))
        if iw!=le(i,bitwidth(i)):return False
        E,d=routine_at(i);F=ordered_parse(Fraw)
        if raw(F)!=Fraw:return False
        return verify(F,E,m,d,clock,anchor_generator(m),bytes(p))
    except (ValueError,TypeError,IndexError,AssertionError):return False

def branch_table(m,n):
    target=2*m+1+n+2+1;q=target+4;rs=[]
    for s,a,b,c in product(range(q),range(4),range(3),range(3)):
        dest=s+1;im=1;emit=0;wb=b;mb=1
        if s<target:im=2
        elif s==target:
            wb=2 if a==2 else 1;im=2 # store first bit as nonblank trit
        elif s==target+1:emit=2 # scale 1
        elif s==target+2:emit=1+(b==2) # read stored first bit
        else:emit=1+((a==2)^(b==2)) # second hidden bit xor stored bit
        rs.append(N.Row(dest,(wb,c,im,mb,1,emit)))
    return bytes(N.serialize(rs,q,2))

def trace(E,f,T):
    q,rs=N.parse(E,2);M=N.Machine(f,2,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    def snap():return (M.s,M.h,tuple(M.head),tuple(tuple(t.get(i,0) for i in range(T+1)) for t in M.tapes),tuple(M.out))
    rows=[snap()]
    for j in range(T):M.step();rows.append(snap())
    return rows

def history(E,f,d,paid,rows):
    # Verify actual full physical state history; paid unary time supplies
    # all tape cell dimensions before any loop. No unbounded power.
    if d<1 or any(x!=1 for x in paid):return None
    parsed=N.parse(E,2)
    if parsed is None:return [] if not paid and not rows else None
    T=len(paid)
    if not paid_power(len(f)+2,d,T) or len(rows)!=T+1:return None
    q,rs=parsed;z=(0,0,(0,0),((0,)*(T+1),(0,)*(T+1)),())
    if rows[0]!=z:return None
    for j in range(T):
        st,h,hs,cells,out=z
        if st<q:
            r=rs[N.scan_index(st,N.read_input(f,h),tuple(cells[i][hs[i]] for i in range(2)))];a=r.actions
            cs=[]
            for i in range(2):
                cl=list(cells[i]);cl[hs[i]]=a[i];cs.append(tuple(cl))
            z=(r.dest,N.move_input(len(f),h,a[2]) if hasattr(N,'move_input') else min(len(f)+1,N.move(h,a[2])),tuple(N.move(hs[i],a[3+i]) for i in range(2)),tuple(cs),out+((a[5]==2,) if a[5] else ()))
        if z!=rows[j+1]:return None
    return list(z[-1]) if z[0]==q else []

def constant_table(out):
    q=len(out);rs=[]
    for s,a,b,c in product(range(q),range(4),range(3),range(3)):
        rs.append(N.Row(s+1,(b,c,1,1,1,1+out[s])))
    return bytes(N.serialize(rs,q,2))

def pair_guard(m,hr,dr,anchor,pack):
    # Concrete h→D pair, with two exact paid physical histories. The Lean
    # guard checks complete indexed first-i prefix and whole recipe menus.
    hcode,hd=hr;dcode,dd=dr;hpay,hh,dpay,dh=pack
    w=history(hcode,[1]*m,hd,hpay,hh)
    if w is None:return False
    w=Q.unmark(bytes(w))
    if w is None:return True # impossible actual marked witness
    o=history(dcode,inp(m,w),dd,dpay,dh)
    return o is not None and not out_valid(o,anchor)

if __name__=='__main__':
    # Proof-generated reduct from previous A2678: eliminate x2 of
    # A=(x1)∧(¬x1∨x2), result F=(x1); back-substitute x2=x1.
    A=[[1],[-1,2]];F=[[1]];anchors={1:A};m=1;d=1;T=len(inp(m,[0]))+2;clock=[1]*T
    runs=bits_checked=0
    for mode in ('good','flip','timeout'):
        E=decoder_table(m,1,mode=='flip',mode=='timeout')
        C,G,y,L,w=bad(F,E,m,d,clock,anchors)
        for b in ([0],[1]):
            a=C.extension(b);o=actual(E,m,b,T)
            assert bool(Q.val(G,Q.mark(a)))==bool(sat(F,b) and not out_valid(o,anchors));runs+=1
            Y=a[abs(y)-1]^(y<0);ls=[a[abs(z)-1]^(z<0) for z in L];ws=[a[abs(z)-1]^(z<0) for z in w]
            if o is not None:assert Y and sum(ls)==1 and ws[:ls.index(1)]==o
            else:assert not Y
            bits_checked+=len(ls)+len(ws)+1
        if mode=='good':
            P=RUP(G);p=P.finish();assert verify(F,E,m,d,clock,anchors,p)
            print('actual proof-generated reduct general decoder receipt raw',len(G),'proof',len(p),'native code',len(E),'clock',T,'rows',C.n,'RUP',P.rups)
            assert not verify(F,E,m,d,clock[:-1],anchors,p)
            assert not verify(F,E,m,d+1,clock,anchors,p)
            assert not verify(F,E,m,d,clock,anchors,p[:-1]+bytes([1-p[-1]]))
            packet=receipt(E,d,clock,p);assert verify_indexed_bad(m,raw(F),packet,lambda m:anchors)
            assert not verify_indexed_bad(m,raw(F),packet[:-1]+bytes([0]),lambda m:anchors)
            assert routine_at(word_code(frame([E,[]])))==(E,d)
            print('actual historical routine index and paid framed transport receipt',len(packet),'bits')
        else:assert Q.val(G,Q.mark(C.extension([1])))
    print('actual native decoder executions',runs,'output/length/terminal bit checks',bits_checked,'three malformed/unpaid proof rejects; flip and timeout genuine bad witnesses')

    # Actual hidden-dependent branches, work write/read and input motion.
    F2=[[1,-1],[2,-2]];A2={1:[[1,2],[-1,-2]]};T2=len(inp(m,[0,0]))+2;E2=branch_table(m,2)
    C2,G2,y2,l2,w2=bad(F2,E2,m,1,[1]*T2,A2);dc=0
    for b in product((0,1),repeat=2):
        o=actual(E2,m,b,T2);a=C2.extension(b)
        assert o==[1,b[0],b[0]^b[1]]
        assert bool(Q.val(G2,Q.mark(a)))==bool(not out_valid(o,A2));dc+=1
    print('dynamic symbolic branch/work-read controls',dc,'circuit variables',C2.n,'native bad bits',len(G2))
    # Nonvacuous physically paid first-prefix pair: h outputs marked [1],
    # decoder succeeds on it (reject guard), or flips it (accept guard).
    H=constant_table([1,1]);hp=[1]*(m+2);hh=trace(H,[1]*m,len(hp));dp=[1]*T
    Dgood=decoder_table(m,1);Dflip=decoder_table(m,1,True)
    df=inp(m,[1]);gh=trace(Dgood,df,T);fh=trace(Dflip,df,T)
    assert not pair_guard(m,(H,1),(Dgood,1),anchors,(hp,hh,dp,gh))
    assert pair_guard(m,(H,1),(Dflip,1),anchors,(hp,hh,dp,fh))
    assert not pair_guard(m,(H,1),(Dflip,1),anchors,(hp,hh,dp,fh[:-1]))
    bogus=list(fh);bogus[1]=bogus[0]
    assert not pair_guard(m,(H,1),(Dflip,1),anchors,(hp,hh,dp,bogus))
    assert not pair_guard(m,(H,2),(Dflip,1),anchors,(hp,hh,dp,fh))
    print('actual two-history guard: genuine extraction rejected, actual failure accepted, three truncation/transition/clock tamper rejects; physical rows',len(hh)+len(fh))
