from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
sys.path.insert(0,str(cont/'C1505_C1512/A1510'))
import closure2sat as raw
U=Q.mark((1,))
def enc(C):return tuple(N.encode_formula(C))
def parse(F):return raw.parse(Q.mark(F))
def easy(F):
    C=parse(F)
    if C is None:return None
    for b in (0,1):
        w=(b,)*raw.width(C)
        if Q.val(Q.mark(F),Q.mark(w)):return w
    return None
def hard(A,F):return parse(F) is not None and F[:len(A)]==A
def project(A,F,w):
    assert hard(A,F) and Q.val(Q.mark(F),Q.mark(w))
    out=w[:raw.width(parse(A))]
    assert Q.val(Q.mark(A),Q.mark(out))
    return out

# Literal 3-bit parser (mode, sign, global0,global1, hit0,hit1, bits offset, partial token)
initial=(0,0,True,True,False,False,0,0)
def step_parser(s,b):
    mode,sg,g0,g1,h0,h1,k,t=s
    k+=1;t=2*t+b
    if k<3:return mode,sg,g0,g1,h0,h1,k,t
    if mode==0:
        if t!=0:return None
        mode=1;h0=h1=False
    elif mode==1:
        if t==1:
            mode=0;g0=g0 and h0;g1=g1 and h1
            h0=h1=False
        elif t in (2,3):
            mode=2;sg=int(t==2)
        else:return None
    elif mode==2:
        if t!=4:return None
        mode=3
    elif mode==3:
        if t==5:
            h0=h0 or sg==0;h1=h1 or sg==1;mode=1;sg=0
        elif t!=4:return None
    return mode,sg,g0,g1,h0,h1,0,0

def compile_dict(A,B):
    assert parse(A) is not None and A
    assert all(not hard(A,K) and easy(K) is None and Q.val(Q.mark(K),Q.mark(w)) for K,w in B.items())
    pref={K[:j] for K in B for j in range(len(K)+1)}
    S=('start',)
    def step(s,a):
        if s==S:return (0,() if pref else None,initial) if a==0 else 'N'
        ap,p,pa=s
        if a==0:return 'N'
        if a==3:
            mode,sg,g0,g1,h0,h1,k,t=pa
            return 'Y' if mode==0 and k==0 and (g0 or g1 or p in B) else 'N'
        b=a-1
        if ap>=0:
            if A[ap]!=b:ap=-1
            else:
                ap+=1
                if ap==len(A):return 'N'
        pp=step_parser(pa,b)
        if pp is None:return 'N'
        if p is not None:
            p=p+(b,)
            if p not in pref:p=None
        return ap,p,pp
    names=[S];ids={S:0}
    for s in names:
      for a in range(4):
        d=step(s,a)
        if d not in ('Y','N') and d not in ids:
            ids[d]=len(names);names.append(d)
    q=len(names);rs=[]
    act=(0,)*5+(2,)+(1,)*5
    for s in names:
      for a in range(4):
        d=step(s,a);r=N.Row(q if d=='Y' else q+1 if d=='N' else ids[d],act)
        rs.extend([r]*243)
    rs=tuple(rs);E=N.serialize(rs,q,5);assert N.parse(E,5)==(q,rs)
    return E,(q,rs)

def run(E,ep,F,A,B,full=True):
    q,rs=ep
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    H=[P.snap(M)]
    while M.s<q:
        M.step();H.append(P.snap(M));assert M.t<=len(F)+2
    w=None if hard(A,F) else easy(F)
    if w is None and not hard(A,F):w=B.get(F)
    expect=w is not None
    assert expect==(M.s==q)
    if not full:return expect,w,len(H)
    if expect:assert Q.val(Q.mark(F),Q.mark(w))
    z=Q.packet(P.build(E,F,H,1,w))
    assert Q.qcheck(E,U,Q.mark(F),bytearray(),z,ep)
    return z,w,len(H)

A=enc([[(0,1),(1,1)],[(0,0)],[(2,1)]])
aw=(0,1,1);assert Q.val(Q.mark(A),Q.mark(aw)) and easy(A) is None
R=enc([[(0,1)],[(1,0)]])
rw=(1,0);assert easy(R) is None and not hard(A,R)
ta=enc([[(0,1),(0,0)],[(2,0),(2,1)]])
tb=enc([[(3,0),(3,1)]])
# Fixed 4-stage diagram. Stage formulas use serialized e state count, row data
# and prior complete exact Q record/time; residual key stable but hard/easy raw
# keys change with code and history, unlimited clause suffix lengths permitted.
def pass_run(B,attempt_recover=False):
    E,ep=compile_dict(A,B);q,rs=ep
    qs=[];zs=[]
    hardvar=enc([[(3,0),(3,1)]]*(1+len(E)%3))
    F=A+hardvar
    z,w,_=run(E,ep,F,A,B);assert w is None;qs.append(F);zs.append(z)
    old=Q.decode(E,Q.mark(F),U,z,ep)
    F=ta*(1+(old.t+len(z)+rs[0].dest)%2)
    z,w,_=run(E,ep,F,A,B);assert w is not None;qs.append(F);zs.append(z)
    F=R
    z,w,_=run(E,ep,F,A,B);qs.append(F);zs.append(z)
    old=Q.decode(E,Q.mark(F),U,z,ep)
    F=A+tb*(1+(len(z)+old.t+int(old.yes))%3)
    z,w,_=run(E,ep,F,A,B);assert w is None;qs.append(F);zs.append(z)
    # Challenges may inspect E and Q. For hard queries supply actual invalid
    # all-zero width-correct challenge except explicit recovery branch.
    rec=[];prom=[]
    for i,(F,z) in enumerate(zip(qs,zs)):
        wc=raw.width(parse(F))
        if hard(A,F):
            w=aw+(0,)*(wc-len(aw)) if attempt_recover else (0,)*wc
        elif F==R:w=rw
        else:w=(1,)*wc
        w=Q.mark(w)
        if not Q.qcheck(E,U,Q.mark(F),w,z,ep):
            assert Q.val(Q.mark(F),w)
            if hard(A,F):rec.append(project(A,F,tuple(Q.unmark(w))))
            else:prom.append((F,tuple(Q.unmark(w))))
    return E,ep,qs,zs,prom,rec

B={};counts=[];bits=0;hardkeys=set();easykeys=set()
for it in range(3):
    E,ep,qs,zs,prom,rec=pass_run(B)
    assert not rec
    bits+=sum(map(len,zs));hardkeys.update(F for F in qs if hard(A,F));easykeys.update(F for F in qs if not hard(A,F) and easy(F) is not None)
    counts.append((ep[0],tuple(len(F) for F in qs),tuple(Q.decode(E,Q.mark(F),U,z,ep).yes for F,z in zip(qs,zs)),len(prom)))
    if not prom:break
    for F,w in prom:assert F not in B;B[F]=w
assert len(B)==1 and not prom and len(counts)==2
assert len(hardkeys)>=2 and len(easykeys)>=1
EE,ee,ff,zz,pp,recovery=pass_run(B,True);assert recovery and all(w==aw for w in recovery)
# Exhaustive tiny parser and code/width cases; replay actual physical terminal
# for genuine legal/malformed raw keys, not full packed Q for every case.
morecases=0
for n in (0,1,2,3):
    if n==0:
        cases=[[],[[]]]
    else:
        cases=[ [[(i,b)] for i,b in zip(range(n),bs)] for bs in product((0,1),repeat=n)]
        cases += [[[(i,0),(i,1)] for i in range(n)]]
    for C in cases:
        F=enc(C)
        run(E,ep,F,A,B,False);morecases+=1
for F in (R[:-1],(1,0,1),ta[:-3],A+(0,)):
    run(E,ep,F,A,B,False);morecases+=1
# Exact old periodic-trie escape family handled by the new fallback:
# reverse taut order and high variable names, arbitrary syntax not keys.
for C in ([[(0,1),(0,0)]]*4,[[(3,0),(3,1)]]*3,[[(2,1),(2,0)],[(1,1),(0,0)]]):
    F=enc(C);ok,w,_=run(E,ep,F,A,B,False);assert ok and Q.val(Q.mark(F),Q.mark(w));morecases+=1
print('actual homogeneous+anchor-prefix+residual native passes',counts)
print('hard raw keys across passes',len(hardkeys),'easy raw keys',len(easykeys),'residual promotions',len(B),'full Q packet bits',bits,'anchor recovery projections',len(recovery),'extra native terminal cases',morecases)
