"""Literal synthesis QBF ∃a∀z∃w,selectors; checked Q-res derivation,
direct first surviving UR extraction and native ER of negative row."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C2865_C2872/R2865'),str(R/'C2537_C2544/R2537'),str(R/'C2001_C2008/G2004')]
import menu as M
import native_prefix as P
import packed_q as Q
N=Q.N
cl=M.cl
def bits(x,k):return tuple(bool(x>>i&1) for i in range(k))
def cube(x,k):return cl((i,b) for i,b in enumerate(bits(x,k)))
def negcube(x,k):return cl((i,not b) for i,b in enumerate(bits(x,k)))
n=5;v=(5,6);w=(7,8);B=(1,5,6,30)
F=[negcube(a,n) for a in range(2**n) if a<=0 or 30%a]
# nonconstant visible witness; row 5 impossible; row 30 two completions.
for a,i,b in ((1,0,False),(1,1,True),(5,0,True),(5,0,False),
              (6,0,True),(6,1,False),(30,0,True)):
    F.append(negcube(a,n)|cl([(v[i],b)]))
raw=N.encode_formula([sorted(c) for c in F])
shift=lambda x: x if x<n else w[v.index(x)]
H=[cl((shift(i),b) for i,b in c) for c in F]
T={a:9+j for j,a in enumerate(B)}
tOR=len(H);H.append(cl((t,True) for t in T.values()));tl={}
for a,t in T.items():
    for i,b in cube(a,n):
        tl[a,i]=len(H);H.append(cl([(t,False),(i,b)]))
S=[9+len(T)+j for j in range(len(F))]
sOR=len(H);H.append(cl((s,True) for s in S));sl={}
for j,c in enumerate(F):
    for l in c:
        i,b=l;sl[j,l]=len(H);H.append(cl([(S[j],False),(i,not b)]))
matrix=N.encode_formula([sorted(c) for c in H])
assert P.parse_raw(Q.mark(matrix))==[frozenset(i+1 if b else -(i+1) for i,b in c) for c in H]
# Q-res records: existential resolution (a,w,T,S), universal reduction
# only with no right-of-z existentials in parent. No tautological lines.
proof=[('ax',i,c) for i,c in enumerate(H)]
def resolve(i,j,p):
    if (p,True) not in proof[i][-1]:i,j=j,i
    c=M.res(proof[i][-1],proof[j][-1],p)
    proof.append(('r',i,j,p,c));return len(proof)-1
def reduce(i):
    c=proof[i][-1];assert all(z<7 for z,b in c)
    d=cl((z,b) for z,b in c if z not in v)
    if c==d:return i
    proof.append(('u',i,d));return len(proof)-1
blocks={}
for a in B:
    if a==5:
        A=H.index(negcube(a,n)|cl([(w[0],True)]))
        B0=H.index(negcube(a,n)|cl([(w[0],False)]))
        idx=resolve(A,B0,w[0])
    else:
        zz=(False,True) if a==1 else (True,False)
        e=dict(cube(a,n))|dict(zip(v,zz))
        assert N.raw_verify(raw,bits(a,n)+zz)
        idx=sOR
        for j,c in enumerate(F):
            l=next(l for l in c if e[l[0]]==l[1])
            idx=resolve(idx,sl[j,l],S[j])
        idx=reduce(idx)
    assert proof[idx][-1]<=negcube(a,n)
    for i,b in list(proof[idx][-1]):
        idx=resolve(idx,tl[a,i],i)
    assert proof[idx][-1]==cl([(T[a],False)])
    blocks[a]=idx
end=tOR
for a in B:end=resolve(end,blocks[a],T[a])
assert end==len(proof)-1 and not proof[-1][-1]
for i,r in enumerate(proof):
    C=r[-1];assert not any((x,not b) in C for x,b in C)
    if r[0]=='ax':assert H[r[1]]==C
    elif r[0]=='r':
        _,a,b,p,c=r;assert a<i and b<i and p not in v
        assert c==M.res(proof[a][-1],proof[b][-1],p)
    else:
        _,j,c=r;assert j<i
        assert all(x<7 for x,b in proof[j][-1])
        assert c==cl((x,b) for x,b in proof[j][-1] if x not in v)
def restrict(c,e):
    if any(x in e and e[x]==b for x,b in c):return None
    return cl((x,b) for x,b in c if x not in e)

# Given a literal outer assignment, scan to first retained UR, preserving
# a genuine propositional subclause proof. Stop BEFORE universal reduction.
def first_strategy(alpha):
    e=dict(cube(alpha,n));F1=[];axmap={}
    for j,c in enumerate(H):
        rc=restrict(c,e)
        if rc is not None:axmap[j]=len(F1);F1.append(rc)
    P1=[];mp={};z=None
    def emit(r):P1.append(r);return len(P1)-1
    for j,r in enumerate(proof):
        c=restrict(r[-1],e)
        if c is None:continue
        if r[0]=='u':
            out=mp[r[1]];C=P1[out][-1];assert all(x in v for x,b in C)
            z={x:False for x in v};z.update((x,not b) for x,b in C)
            return z,F1,P1[:out+1],out
        if r[0]=='ax':out=emit(('ax',axmap[r[1]],c))
        else:
            _,i,k,p,_=r
            if p in e:out=mp[k if e[p] else i]
            else:
                A,B0=mp[i],mp[k];a,b=P1[A][-1],P1[B0][-1]
                if (p,True) not in a:out=A
                elif (p,False) not in b:out=B0
                else:out=emit(('r',A,B0,p,M.res(a,b,p)))
        assert P1[out][-1]<=c;mp[j]=out
    out=mp[len(proof)-1];assert not P1[out][-1]
    return {x:False for x in v},F1,P1[:out+1],out
# Restrict a propositional proof of a clause (not necessarily empty yet)
# by constants which falsify that terminal clause, obtaining real ref.
def restrict_to_empty(F0,P0,e):
    F1=[];axmap={}
    for j,c in enumerate(F0):
        rc=restrict(c,e)
        if rc is not None:axmap[j]=len(F1);F1.append(rc)
    P1=[];mp={}
    def emit(r):P1.append(r);return len(P1)-1
    for j,r in enumerate(P0):
        c=restrict(r[-1],e)
        if c is None:continue
        if r[0]=='ax':out=emit(('ax',axmap[r[1]],c))
        else:
            _,i,k,p,_=r
            if p in e:out=mp[k if e[p] else i]
            else:
                A,B0=mp[i],mp[k];a,b=P1[A][-1],P1[B0][-1]
                if (p,True) not in a:out=A
                elif (p,False) not in b:out=B0
                else:out=emit(('r',A,B0,p,M.res(a,b,p)))
        assert P1[out][-1]<=c;mp[j]=out
    out=mp[len(P0)-1];assert not P1[out][-1]
    P1=P1[:out+1];M.verify(F1,P1);return F1,P1
def native(F0,P0):
    raw0=P.raw([sorted(c) for c in F0]);rec=[];mp=[]
    enc=lambda c:sorted(i+1 if b else -(i+1) for i,b in c)
    for r in P0:
        if r[0]=='ax':mp.append(r[1])
        else:
            _,i,j,p,c=r;mp.append(len(F0)+len(rec));rec.append(['s',mp[i],mp[j],p+1,enc(c)])
    er=P.encode_proof(rec,mp[-1])
    assert P.check_er_native(raw0,er) and not P.check_er_native(raw0,er[:-1])
    return len(rec),len(er)
pc=nc=checks=0
for a in B:
    z,F1,P1,end=first_strategy(a);zz=tuple(z[i] for i in v)
    f2,p2=restrict_to_empty(F1,P1,z);e=dict(cube(a,n))|z
    valid=N.raw_verify(raw,bits(a,n)+zz)
    for ww in product((False,True),repeat=len(v)):
        actual=N.raw_verify(raw,bits(a,n)+ww)
        assert not (actual and not valid);checks+=1
    if valid:
        code=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*972,1,5)
        q,T0=N.parse(code,5);m=N.Machine(raw,5,q,lambda s,a,b:T0[N.scan_index(s,a,b)]);hist=[Q.snap(m)];m.step();hist.append(Q.snap(m))
        rec=Q.build(code,raw,hist,1,bits(a,n)+zz)
        assert Q.check_q(code,Q.mark(raw),Q.mark([1]),Q.mark(()),rec,(q,T0));pc+=1
        print('a',a,'strategy',zz,'genuine Q pass')
    else:
        j=next(j for j,c in enumerate(F) if not any(e[i]==b for i,b in c))
        ext={t:b==a for b,t in T.items()}|{s:k==j for k,s in enumerate(S)}
        f3,p3=restrict_to_empty(f2,p2,ext)
        expected=[c for row in F if (c:=restrict(cl((shift(i),b) for i,b in row),dict(cube(a,n)))) is not None]
        assert f3==expected
        print('a',a,'strategy',zz,'negative row actual native ER records/bits',native(f3,p3));nc+=1
print('matrix physical raw bits',len(matrix),'Q-res proof lines',len(proof),'positive native Q',pc,'negative native ER',nc,'row Val tests',checks)
