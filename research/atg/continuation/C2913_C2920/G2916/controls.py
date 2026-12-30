"""Actual shared-seed PC interpolation over symmetry quotient and native support."""
from pathlib import Path
import itertools,sys,collections
base=Path(__file__).resolve().parents[2]
P=base/'C2889_C2896/R2889/pc_seed.py'
ns={'__file__':str(P)};s=P.read_text();exec(s[:s.index('k4=list')],ns)
Q,N,one,var,times,mul,clausepoly,verify,restrict,saturate=(ns[k] for k in ('Q','N','one','var','times','mul','clausepoly','verify','restrict','saturate'))
def raw(cs):return N.encode_formula(tuple(tuple(c) for c in cs))
def packet(code,f,w,d=1):
    q,tab=N.parse(code,5);M=N.Machine(f,5,q,lambda s,a,w:tab[N.scan_index(s,a,w)])
    hist=[Q.snap(M)];M.step();hist.append(Q.snap(M))
    rec=Q.build(code,f,hist,d,w)
    assert Q.check_q(code,Q.mark(f),Q.mark([1]*d),Q.mark(()),rec)
    return rec
code=N.serialize((N.Row(1,(0,)*5+(1,)*6),)*972,1,5)
h=6;r=2;w=3 # per-copy projection 2 bits + hidden tag
seed=list(range(2*w,2*w+h));sels=list(range(2*w+h,2*w+h+2*r))
L=[(0,2,4),(1,3,5)]
def obs(s):return tuple(bool(sum(s[j] for j in group)%2) for group in L)
A=[];blocks=[]
for i,g in enumerate(L):
    sc=[i,*[seed[j] for j in g]];ids=[]
    for bits in itertools.product((0,1),repeat=len(sc)):
        if sum(bits)%2:
            ids.append(len(A));A.append([(v,not b) for v,b in zip(sc,bits)])
    blocks.append(ids)
# padding tag hidden t allowed only if output bit0=1, reset to zero always valid
A += [[(r,False),(0,True)]]
H=A+[[(v+w if v<w else v,b) for v,b in c] for c in A]
j0=len(H);H.append([(q,True) for q in sels]);links=[]
for i in range(r):
    for b in (0,1):
        q=sels[2*i+b];links.append((len(H),len(H)+1))
        H.extend([[(q,False),(i,bool(b))],[(q,False),(i+w,not b)]])
ax=list(map(clausepoly,H));P0=[('a',i,p) for i,p in enumerate(ax)]
def xx(a,b):
    P0.append(('x',a,b,P0[a][-1]^P0[b][-1]));return len(P0)-1
def mm(a,v):
    P0.append(('m',a,v,mul(P0[a][-1],v)));return len(P0)-1
eq=[]
for ids in blocks:
    S=[]
    for side in (0,1):
        jj=[i+side*len(A) for i in ids];cur=jj[0]
        for j in jj[1:]:cur=xx(cur,j)
        S.append(cur)
    eq.append(xx(*S))
for i,j in enumerate(eq):assert P0[j][-1]==var(i)^var(i+w)
zeroq=[]
for i,(a,b) in enumerate(links):
    q=sels[i];z=xx(xx(a,b),mm(eq[i//2],q));assert P0[z][-1]==var(q);zeroq.append(z)
cur=j0
# Cancel every nonempty OR monomial by explicit PC multiplication of q=0.
for bits in itertools.product((0,1),repeat=len(sels)):
    if not any(bits):continue
    ids=[i for i,b in enumerate(bits) if b];idx=zeroq[ids[0]]
    for j in ids[1:]:idx=mm(idx,sels[j])
    cur=xx(cur,idx)
verify(ax,P0)
def extract(s):
    vals=[];nrec=0
    for i in range(r):
        R0={v:b for v,b in zip(seed,s)}|{q:False for q in sels};R0[sels[2*i]]=True
        ax1,pr=restrict(ax,P0,R0)
        sides=[[],[]]
        for p in ax1:
            if not p:continue
            V={v for m in p for v in m}
            assert V
            side=int(min(V)>=w);assert all((v>=w)==bool(side) for v in V)
            sides[side].append(p)
        re=[]
        for side in (0,1):
            vs=set(range(side*w,(side+1)*w))
            S={tuple(v for v in m if v in vs) for row in pr for m in row[-1]}
            a,rows=saturate(sides[side],S,vs);re.append(a);nrec+=len(rows)
        assert re.count(True)==1
        # left is pinned bit0, right bit1. Refuted left => bit1.
        vals.append(re[0])
    return tuple(vals),nrec
# Genuine old tautological first key carries arbitrary seed packet; actual
# target raw formula tautological on projected syndrome bits.
F=raw([[(i,True),(i,False)] for i in range(r)])
G=raw([[(i,True),(i,False)] for i in range(h)])
reps=list(itertools.product((False,True),repeat=r))
menu={};records=0
for z in reps:
    s=z+(False,)*(h-r);v,nrec=extract(s);assert v==z;menu[s]=v;records+=nrec
native=toggle=source=0
# Actual A copy with seed remapped to contiguous source variables.
Ar=raw([[(v if v<w else w+seed.index(v),b) for v,b in c] for c in A]+[[(w+i,True),(w+i,False)] for i in range(h)])
for s in itertools.product((False,True),repeat=h):
    p=packet(code,G,s);native+=1;z=obs(s);t=list(s)
    # hidden tag 0 is always allowed; multiplicity may vary with z0.
    assert N.raw_verify(Ar,z+(False,)+s);source+=1
    for j in range(r,h):
        if t[j]:
            t[j]=not t[j];t[j%2]=not t[j%2]
            assert obs(t)==z
            assert N.raw_verify(Ar,z+(False,)+tuple(t));source+=1
            p=packet(code,G,t);native+=1;toggle+=1
    assert tuple(t)==z+(False,)*(h-r)
    assert menu[tuple(t)]==z and N.raw_verify(F,z)
    packet(code,F,z);native+=1
print('actual shared full-seed PC lines',len(P0),'monomial records',sum(len(p[-1]) for p in P0),
      'quotient reps',len(menu),'side interpolation records',records,'kernel toggles',toggle,
      'source Val',source,'genuine Q',native)
# Exact support matrix rank from actual valid native source packets.
def rank(M,p):
    A=[list(a) for a in M];rows=len(A);cols=len(A[0]);r=0
    for j in range(cols):
        i=next((i for i in range(r,rows) if A[i][j]%p),None)
        if i is None:continue
        A[i],A[r]=A[r],A[i];u=pow(A[r][j],-1,p);A[r]=[a*u%p for a in A[r]]
        for i in range(r+1,rows):
            u=A[i][j];A[i]=[(a-u*b)%p for a,b in zip(A[i],A[r])]
        r+=1
    return r
for rows,n in [([[(0,True),(1,True)]],2),([[(0,True)],[(0,False)]],1),([[(0,True)],[(1,False)]],2)]:
    target=raw(rows);src=raw([[(i,True),(i,False)] for i in range(n)])
    xs=list(itertools.product((False,True),repeat=n));M=[];zset=set()
    for i,x in enumerate(xs):
        # genuine prior YES packet on each unconstrained teacher witness
        packet(code,src,x);native+=1
        ok=N.raw_verify(target,x)
        M.append([int(ok and x==z) for z in xs])
        if ok:packet(code,target,x);native+=1;zset.add(x)
    for p in (2,3,5,7):assert rank(M,p)==len(zset)
    print('actual valid support rank',n,len(zset),'all four places', 'full fibres',len(xs))
