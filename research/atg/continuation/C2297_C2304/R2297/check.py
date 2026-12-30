"""Actual historical Q witness-column noisy phase controls, signed dissociation,
and bounded-error peeling. No assumed winning proof or crypto evidence."""
from pathlib import Path
from itertools import product
import random,sys,math

def add(x,y,M):return tuple((a+b)%M for a,b in zip(x,y))
def sub(x,y,M):return tuple((a-b)%M for a,b in zip(x,y))
def dot(x,y,M):return sum(a*b for a,b in zip(x,y))%M
def cnorm(x,M):x=x%M;return min(x,M-x)

def dissociate(V,I,M):
    """Greedy maximal dissociation; finite diagnostic, not P-time advice finder."""
    r=len(V[0]); chosen=[]; sums={tuple([0]*r):0}
    for j in I:
        shift={add(x,V[j],M):m|(1<<len(chosen)) for x,m in sums.items()}
        if sums.keys().isdisjoint(shift):
            sums.update(shift);chosen.append(j)
    L=len(chosen)
    assert len(sums)==1<<L and (1<<L)<=M**r
    reps={}
    for j in I:
        x=next((x for x in sums if add(x,V[j],M) in sums),None)
        assert x is not None
        a=sums[add(x,V[j],M)];b=sums[x]
        signs=[((a>>i)&1)-((b>>i)&1) for i in range(L)]
        v=tuple(sum(signs[i]*V[k][l] for i,k in enumerate(chosen))%M for l in range(r))
        assert v==V[j] and all(c in (-1,0,1) for c in signs)
        reps[j]=signs
    return chosen,reps

def peel(V,M,q):
    I=list(range(len(V)));layers=[]
    for t in range(q+1):
        ix,reps=dissociate(V,I,M);layers.append((ix,reps));S=set(ix)
        I=[j for j in I if j not in S]
    return layers

rng=random.Random(2297);decomp=layers_n=0
for M,r in product((2,3,4,5,6,8,9,12),(1,2,3)):
    for i in range(10):
        V=[tuple(rng.randrange(M) for _ in range(r)) for j in range(9)]
        layers=peel(V,M,2);allseen=set()
        for ix,reps in layers:
            assert allseen.isdisjoint(ix);allseen.update(ix)
            for j,signs in reps.items():
                u=tuple(rng.randrange(M) for _ in range(r))
                assert dot(u,V[j],M)==sum(c*dot(u,V[k],M) for c,k in zip(signs,ix))%M
                decomp+=1
            layers_n+=1
print("actual signed decomposition finite-group controls",decomp,"layers",layers_n)

# Genuine native one-state immediate-YES source, actual full packed Q records.
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
q=1
rows=[N.Row(q,tuple(w)+(1,)+(1,)*5) for a in range(4) for w in product(range(3),repeat=5)]
E=N.serialize(rows,q,5);ep=N.parse(E,5);Umark=Q.mark((1,))
packet_count=packet_bits=val_checks=nonzero_noise=corrupt_positions=rows_covered=selected_total=0
for n in (1,2,3,4,5):
    raws=tuple(((j,0),(j,1)) for j in range(n))
    T=N.encode_formula(raws);Fcar=Q.mark(T)
    Mch=N.Machine(T,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    hist=[P.snap(Mch)];Mch.step();hist.append(P.snap(Mch));assert Mch.s==q
    words=[];V=[];wbits=[]
    M=2**12;h=M//2;eps=3
    witnesses=list(product((0,1),repeat=n))
    for w in witnesses:
        rec=P.build(E,T,hist,1,w);z=Q.packet(rec)
        assert Q.qcheck(E,Umark,Fcar,bytearray(),z,ep)
        ww=Q.fields(z)[4];assert bytes(ww)==bytes(Q.mark(w))
        assert Q.val(Fcar,ww)
        words.append(bytes(ww));w=tuple(Q.unmark(ww));wbits.append(w)
        V.append((1,)+w+(sum(w)%3,int(w==witnesses[0]),int(w==witnesses[-1])))
        packet_bits+=len(z);packet_count+=1
    r=len(V[0]);L=r*(M.bit_length()-1)
    assert (L+1)*eps<h
    round_lists=peel(V,M,2);picked=[j for ix,_ in round_lists for j in ix];selected_total+=len(picked)
    for i,sign in product(range(n),(0,1)):
        F=Q.mark(N.encode_formula((((i,sign),),)+raws))
        u=[0]*r;u[0]=1;u[n+1]=1
        # Actual half-phase base: h*w_i or h*(1-w_i), plus noise 1+sum(w)%3.
        if sign:u[i+1]=h
        else:u[0]+=h;u[i+1]=-h
        for e,j in enumerate((0,len(words)-1)):
            if not Q.val(F,words[j]):u[n+2+e]=h
        # Literal source reads actual assignment, computes known affine probe
        # and positive spike only for the two actual bad words if invalid.
        valrow=[];phase=[];bad=[]
        for j,w in enumerate(wbits):
            ok=bool(Q.val(F,words[j]));valrow.append(ok);val_checks+=1
            direct=(h*int(w[i]==sign)+1+(sum(w)%3)+h*int(j in (0,len(words)-1) and not ok))%M
            y=dot(u,V[j],M);assert y==direct
            phase.append(y)
            if ok:assert cnorm(y-h,M)<=eps
            elif cnorm(y,M)>eps:bad.append(j);corrupt_positions+=1
            else:assert y!=0;nonzero_noise+=1
        assert len(bad)<=2 and any(valrow)
        assert any(valrow[j] for j in picked);rows_covered+=1
        for ix,reps in round_lists:
            for j,ss in reps.items():
                assert sum(c*phase[k] for c,k in zip(ss,ix))%M==phase[j]
print("historical native Q packets",packet_count,"bits",packet_bits,"actual crossed Val",val_checks)
print("noisy false nonzero",nonzero_noise,"bad invalid exceptions",corrupt_positions,
      "actual covered rows",rows_covered,"total selected words (all n)",selected_total)

# Sharp witness-identity reason for q+1 lists: first generator is truly
# invalid and high-phase, second word has same vector but is genuinely valid.
F=Q.mark(N.encode_formula((((0,1),),)))
words=[Q.mark((0,)),Q.mark((1,))]
V=[(8,),(8,)];M=16
L=peel(V,M,1);assert L[0][0]==[0] and L[1][0]==[1]
assert not Q.val(F,words[0]) and Q.val(F,words[1])
print("exception peeling genuine Val duplicate-vector case",L[0][0],L[1][0])

# Rank-one approximate half-identity at exponentially costly precision:
# N distinct column powers form dissociated set themselves.
for Ncols in range(2,12):
    gap=math.ceil(math.log2(4*Ncols));s=gap*(Ncols-1)+1;M=1<<s;h=M//2;eps=h>>gap
    V=[(1<<(gap*j),) for j in range(Ncols)]
    U=[(1<<(gap*(Ncols-1-i)),) for i in range(Ncols)]
    ix,_=dissociate(V,list(range(Ncols)),M)
    assert len(ix)==Ncols and s>=Ncols
    for i,j in product(range(Ncols),repeat=2):
        b=dot(U[i],V[j],M)
        assert cnorm(b-(h if i==j else 0),M)<=eps
print("rank-one high-precision identity diagnostics",10)

from fractions import Fraction as Fr
from itertools import combinations

def det(A):
    v=[list(map(Fr,row)) for row in A];n=len(v);o=Fr(1)
    for k in range(n):
        j=next((j for j in range(k,n) if v[j][k]),None)
        if j is None:return Fr(0)
        if j!=k:v[k],v[j]=v[j],v[k];o=-o
        d=v[k][k];o*=d
        for j in range(k+1,n):
            x=v[j][k]/d
            for l in range(k,n):v[j][l]-=x*v[k][l]
    return o

def rankQ(A):
    v=[list(map(Fr,row)) for row in A];k=0
    for j in range(len(v[0])):
        i=next((i for i in range(k,len(v)) if v[i][j]),None)
        if i is None:continue
        v[k],v[i]=v[i],v[k];d=v[k][j]
        for i in range(k+1,len(v)):
            c=v[i][j]/d
            for l in range(j,len(v[0])):v[i][l]-=c*v[k][l]
        k+=1
        if k==len(v):break
    return k

def maxvol(A):
    r=rankQ(A);best=Fr(0);UV=None
    for I in combinations(range(len(A)),r):
      for J in combinations(range(len(A[0])),r):
        C=[[A[i][j] for j in J] for i in I];d=abs(det(C))
        if d>best:best=d;UV=I,J,C
    I,J,C=UV;d=det(C);lam=[]
    for f,row in enumerate(A):
        c=[]
        for k in range(r):
            D=[list(v) for v in C];D[k]=[row[j] for j in J]
            c.append(det(D)/d)
        assert all(abs(x)<=1 for x in c)
        assert all(A[f][j]==sum(x*A[i][j] for x,i in zip(c,I)) for j in range(len(A[0])))
        lam.append(c)
    return r,I,lam

def dissociateZ(V):
    r=len(V[0]);S=[];sums={tuple([0]*r):0}
    for j,v in enumerate(V):
        shift={tuple(a+b for a,b in zip(x,v)):m|(1<<len(S)) for x,m in sums.items()}
        if sums.keys().isdisjoint(shift):sums.update(shift);S.append(j)
    reps={}
    for j,v in enumerate(V):
        x=next(x for x in sums if tuple(a+b for a,b in zip(x,v)) in sums)
        a=sums[tuple(a+b for a,b in zip(x,v))];b=sums[x]
        reps[j]=[((a>>i)&1)-((b>>i)&1) for i in range(len(S))]
        assert tuple(sum(c*V[k][l] for c,k in zip(reps[j],S)) for l in range(r))==v
    return S,reps

def circle(x):
    x=x%1;return min(x,1-x)

def realcheck(A,V,p):
    r,I,lam=maxvol(A);h=0
    while max(abs(x) for row in A for x in row)>2**h:h+=1
    a=h+(r+1-1).bit_length()+4
    eta=Fr(1,256*p*r*r*a*a)
    eps=max(circle(x-Fr(v,p)) for row,t in zip(A,V) for x,v in zip(row,t))
    C=[tuple(A[i][j]//eta for i in I) for j in range(len(A[0]))]
    S,reps=dissociateZ(C);L=len(S)
    assert Fr(L+1)*eps+r*(L+1)*eta<Fr(1,p)
    for f,row in enumerate(A):
        for w,signs in reps.items():
            x=sum(c*row[j] for c,j in zip(signs,S))
            assert abs(x-row[w])<=r*(L+1)*eta
            assert (sum(c*V[f][j] for c,j in zip(signs,S))-V[f][w])%p==0
    return r,L,len(A)*len(A[0])

# Same actual source structure with arbitrary rational denominators, not
# uniform finite modulus: use true raw Val, plus paid integer/noise terms.
cells=0;rankselected=[];real_packets=real_bits=0
for n in (1,2,3):
    ww=list(product((0,1),repeat=n));words=[]
    T=N.encode_formula(tuple(((j,0),(j,1)) for j in range(n)));Fcar=Q.mark(T)
    Mch=N.Machine(T,5,1,lambda s,a,w:rows[N.scan_index(s,a,w)])
    hist=[P.snap(Mch)];Mch.step();hist.append(P.snap(Mch))
    for w in ww:
       z=Q.packet(P.build(E,T,hist,1,w))
       assert Q.qcheck(E,Umark,Fcar,bytearray(),z,ep)
       words.append(Q.fields(z)[4]);real_packets+=1;real_bits+=len(z)
    A=[];VV=[]
    for i,sign in product(range(n),(0,1)):
        F=Q.mark(N.encode_formula((((i,sign),),)+tuple(((j,0),(j,1)) for j in range(n))))
        vals=[int(Q.val(F,w)) for w in words]
        VV.append(vals)
        A.append([Fr(ok,2)+(i+1)*sum(Q.unmark(w))+sign+Fr(i+1,1000003+2*j)
                  for j,(ok,w) in enumerate(zip(vals,words))])
    r,L,c=realcheck(A,VV,2);cells+=c;rankselected.append((r,L))
print("real-rank actual Q-source rational phase cells",cells,"r/L",rankselected,"full Q",real_packets,"bits",real_bits)

rng=random.Random(22972);checks=0;ranges=[]
for p in (2,3):
  for _ in range(16):
    for t in (1,2):
      U=[[rng.randint(-3,3) for j in range(t)] for i in range(5)]
      V=[[rng.randint(-3,3) for j in range(t)] for i in range(6)]
      prodm=[[sum(x*y for x,y in zip(a,b)) for b in V] for a in U]
      W=[[x%p for x in row] for row in prodm]
      A=[[Fr((p+1)*x,p)+Fr((i+1)*(j+1),10**7) for j,x in enumerate(row)]for i,row in enumerate(prodm)]
      r,L,c=realcheck(A,W,p);checks+=c;ranges.append((r,L))
print("generic prime-phase max-volume quantization cells",checks,"max r/L",max(ranges))
