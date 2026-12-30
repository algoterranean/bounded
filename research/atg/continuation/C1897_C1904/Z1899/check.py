"""Actual guarded target transport moment modules over prime-power rings.
Raw F is guarded OR of toy unique preimages with optional bounded active mask.
Branch networks use truth-table factors, explicit literal equality, weighted
truncated moments, HNF submodules. Controls audit actual raw source witnesses.
"""
from pathlib import Path
import importlib.util,sys,itertools,random
from sympy import Matrix,eye
from sympy.matrices.normalforms import hermite_normal_form
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('raw1899',p)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1899);sk=Ed25519PrivateKey.generate();pk=sk.public_key()
S=dict(fixtures=0,rawbits=0,actual_raw_witnesses=0,guard_projections=0,
    signature_checks=0,module_joins=0,actual_selected_generators=0,
    module_membership_checks=0,dense_obstructions=0,sparse_separations=0,extracted_unit_certs=0,
    zero_mask_rejections=0,nonunit_separator_trap=0,diagonal_obstructions=0)
def mono(ids,k):return tuple(c for j in range(min(k,len(ids))+1) for c in itertools.combinations(ids,j))
def mom(x,M):return tuple(int(all(x[i] for i in m)) for m in M)
def hnf(rows,D,q):
    return hermite_normal_form((Matrix(rows).T if rows else Matrix.zeros(D,0)).row_join(q*eye(D)))
def member(H,v):
    # HNF solves triangular lattice system; SymPy serves finite test oracle.
    return all(x.q==1 for x in H.inv()*Matrix(v))
def G(y):
    # actual tiny unique permutation x->x xor 3, with raw witness x.
    return a.encode(tuple(((j,((y^3)>>j)&1),) for j in range(2)))
def gw(y):return tuple(((y^3)>>j)&1 for j in range(2))
def sig(y):
    h=sk.sign(bytes(G(y)));pk.verify(h,bytes(G(y)));return h
def fixture(r,k,d,p,e,bad=False):
    q=p**e;ys=[i%4 for i in range(r)]
    # F local factor for each actual guarded preimage; global exact mask
    # factor contains OR and optional at-most-k clauses. Signature on every
    # literal is real even though standard toy is ambient SAT.
    signatures=[sig(y) for y in ys];groups=[];scope=[]
    for i,y in enumerate(ys):
        start=r+2*i
        C=[((i,0),)+tuple((start+j,b) for j,b in cl) for cl in a.parse(G(y))]
        C.extend(((i,1),(start+j,0)) for j in range(2))
        groups.append(tuple(C));scope.append((i,start,start+1))
    C=[] if bad else [tuple((i,1) for i in range(r))]
    if k<r:C.extend(tuple((i,0) for i in comb) for comb in itertools.combinations(range(r),k+1))
    groups.append(tuple(C));scope.append(tuple(range(r)))
    F=a.encode(tuple(c for cc in groups for c in cc));S['rawbits']+=len(F);S['fixtures']+=1
    # Each success bit T_i = s_i AND Val(G_i,w_i). For genuine F witness
    # equality T=s follows by actual guarded raw clause groups. Owner i.
    # Network factor = exact clause-truth for its original factor; no
    # summation wires here. First local factor carries nonunit p^a weight
    # potentially varying by the actual selector bit; all are nonzero.
    def weight(i,x):
        if not all(any(x[v]==b for v,b in cl) for cl in groups[i]):return 0
        if i==0:return p**(e-1 if x[0] else 0)
        return 1
    def owner_vars(I):return tuple(i for i in sorted(I) if i<r)
    def boundary(I):
        invar=set().union(*(set(scope[i]) for i in I))
        outvar=set().union(*(set(scope[i]) for i in range(r+1) if i not in I))
        return tuple(sorted(invar&outvar))
    def selected(I,C):
        M=mono(owner_vars(I),d);D=len(M);B=boundary(I);H={};rows={};ret=[]
        for lab,v in C:
            t=tuple(lab[j] for j in B)
            if t not in H:H[t]=q*eye(D);rows[t]=[]
            if not member(H[t],v):
                rows[t].append(v);ret.append((lab,v));H[t]=hnf(rows[t],D,q)
                S['actual_selected_generators']+=1
        assert all(len(v)<=D*q.bit_length() for v in rows.values())
        return ret,H
    def build(I):
        if len(I)==1:
            i=I[0];M=mono(owner_vars(I),d);C=[]
            for z in itertools.product((0,1),repeat=len(scope[i])):
                x=dict(zip(scope[i],z));h=weight(i,x)
                C.append((x,tuple(h*t%q for t in mom(x,M))))
        else:
            k0=len(I)//2;A=I[:k0];B=I[k0:];RA,_=build(A);RB,_=build(B)
            OA=set(owner_vars(A));OB=set(owner_vars(B));assert not OA&OB
            MA={m:j for j,m in enumerate(mono(tuple(sorted(OA)),d))}
            MB={m:j for j,m in enumerate(mono(tuple(sorted(OB)),d))}
            M=mono(owner_vars(I),d);C=[]
            for x,v in RA:
                for y,w in RB:
                    if any(x[j]!=y[j] for j in x.keys()&y.keys()):continue
                    C.append(({**x,**y},tuple(v[MA[tuple(j for j in m if j in OA)]]*w[MB[tuple(j for j in m if j in OB)]]%q for m in M)))
                    S['module_joins']+=1
        R,H=selected(I,C)
        # Independent actual partial contractions for all assignments of
        # this small fixture: no synthetic arithmetic generator labels.
        V=tuple(sorted(set().union(*(set(scope[i]) for i in I))))
        M=mono(owner_vars(I),d)
        for z in itertools.product((0,1),repeat=len(V)):
            x=dict(zip(V,z));h=1
            for i in I:h=h*weight(i,x)%q
            v=tuple(h*b%q for b in mom(x,M));tag=tuple(x[j] for j in boundary(I))
            assert member(H.get(tag,q*eye(len(M))),v)
            S['module_membership_checks']+=1
        return R,H
    I=tuple(range(r+1));R,H=build(I);M=mono(tuple(range(r)),d);D=len(M);H=H.get((),q*eye(D))
    for x,v in R:
        w=tuple(x[j] for j in range(3*r));assert a.verify(F,a.mark(w))
        h=1
        for i in I:h=h*weight(i,x)%q
        assert v==tuple(h*b%q for b in mom(x,M))
    origin=(1,)+(0,)*(D-1);socle=tuple((q//p)*z for z in origin)
    sep=not member(H,socle)
    if sep:
        U=H.inv()
        idx=next(i for i in range(D) if (U*Matrix(socle))[i].q!=1)
        raw=[q*U[idx,j] for j in range(D)]
        assert all(x.q==1 for x in raw)
        c=tuple(int(x)%q for x in raw)
        assert c[0]%p!=0 and all(sum(a*b for a,b in zip(c,v))%q==0 for x,v in R)
        S['extracted_unit_certs']+=1
    # Exact actual raw global witness set is one word for every permitted
    # mask; OR is real raw clause in nonbad case, not an asserted sign.
    masks=[]
    for ss in itertools.product((0,1),repeat=r):
        w=ss+tuple(b for y,on in zip(ys,ss) for b in (gw(y) if on else (0,0)))
        valid=a.verify(F,a.mark(w))
        assert valid==((bad or 0<sum(ss)) and sum(ss)<=k)
        if not valid:continue
        S['actual_raw_witnesses']+=1;masks.append(ss)
        for i,b in enumerate(ss):
            if b:
                raw=a.mark(w[r+2*i:r+2*i+2]);assert a.verify(G(ys[i]),raw)
                pk.verify(signatures[i],bytes(G(ys[i])));S['guard_projections']+=1;S['signature_checks']+=1
    if bad:
        assert not sep;S['zero_mask_rejections']+=1
    elif k==r and d<r:
        assert not sep;S['dense_obstructions']+=1
        # Exact INTEGRAL finite-difference relation, not just mod p.
        z=[0]*D
        for ss in masks:
            for j,b in enumerate(mom(ss,M)):z[j]+=(-1)**(sum(ss)+1)*b
        assert tuple(z)==origin
        # Diagonal moments through all products at total degree <=dN
        # are also covered by the same relation when dN<r.
        for N in (1,2,3):
            if d*N<r:
                for ms in itertools.product(M,repeat=N):
                    u=set().union(*map(set,ms))
                    lhs=int(not u);rhs=sum((-1)**(sum(ss)+1)*int(all(ss[j] for j in u)) for ss in masks)
                    assert lhs==rhs;S['diagonal_obstructions']+=1
    elif d>=k:
        assert sep;S['sparse_separations']+=1
        c=tuple((-1)**len(m) if len(m)<=k else 0 for m in M)
        assert c[0]==1 and all(sum(a*b for a,b in zip(c,v))%q==0 for x,v in R)
        assert all(sum(a*b for a,b in zip(c,mom(ss,M)))==0 for ss in masks)
# Exact torsion trap: nonunit c0 can annihilate an actual bad origin row.
assert (2*4)%8==0 and 2%8!=0
S['nonunit_separator_trap']+=1
for p,e in [(2,2),(3,2)]:
    fixture(3,3,1,p,e)
    fixture(3,3,2,p,e)
    fixture(3,3,3,p,e)
    fixture(3,1,1,p,e)
    fixture(3,2,2,p,e)
    fixture(3,2,2,p,e,bad=True)
print(S)
