"""Reduced raw SAT witness transports use unchanged historical G2012 Val."""
from pathlib import Path
import sys,itertools,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(cont/'C1505_C1512/A1510'))
import closure2sat as raw

def enc(C):return bytes(raw.encode(tuple(tuple(c) for c in C)))
def mark(w):return bytes(raw.mark(tuple(w)))
def width(C):return raw.width(C)
def assignments(n):return itertools.product((0,1),repeat=n)

# 3CNF exact long-clause split; each auxiliary assigned "no previous literal true".
def split(C):
    n=width(C);B=[];parts=[]
    for c in C:
        r=len(c)
        if r<=3: B.append(c);continue
        aux=tuple(range(n,n+r-3));n+=r-3
        B.append((c[0],c[1],(aux[0],1)))
        for j in range(1,len(aux)):B.append(((aux[j-1],0),c[j+1],(aux[j],1)))
        B.append(((aux[-1],0),c[-2],c[-1]));parts.append((c,aux))
    return tuple(B),parts

def lift(C,parts,w):
    out=list(w)
    for c,aux in parts:
        for j,i in enumerate(aux):
            assert len(out)==i
            out.append(int(not any(w[v]==b for v,b in c[:j+2])))
    return tuple(out)

def rename(C):
    names=sorted({v for c in C for v,b in c});lookup={v:j for j,v in enumerate(names)}
    return tuple(tuple((lookup[v],b) for v,b in c) for c in C),names
rng=random.Random(2382)
cases=[(),((),),(((0,0),),((0,1),)),(((0,1),(1,0),(0,0),(3,1),(3,0)),)]
for _ in range(74):
    n=rng.randrange(1,5)
    cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,7))) for _ in range(rng.randrange(0,4))))
nf=nrev=ndense=0;expanded=0
for C in cases:
    F=enc(C);B,parts=split(C);G=enc(B);assert max(map(len,B),default=0)<=3
    expanded+=len(G)>len(F)
    for w in assignments(width(C)):
        y=lift(C,parts,w);assert width(B)==len(y)
        assert Q.val(F,mark(w))==Q.val(G,mark(y));nf+=1
    for y in assignments(width(B)):
        if Q.val(G,mark(y)):assert Q.val(F,mark(y[:width(C)]))
        nrev+=1
    D,names=rename(C);K=enc(D)
    for w in assignments(width(C)):
        assert Q.val(F,mark(w))==Q.val(K,mark(tuple(w[i] for i in names)));ndense+=1
    for y in assignments(len(names)):
        lookup=dict(zip(names,y));w=tuple(lookup.get(i,0) for i in range(width(C)))
        assert Q.val(F,mark(w))==Q.val(K,mark(y));ndense+=1
    assert not Q.val(F,b'') and not Q.val(G,b'') and not Q.val(K,b'')
# Binary name encodings use assignment by occurring identifiers (not 2**bitwidth dense bits).
names=[2**100+1,2**100+9,2**150+3]; C=(((names[0],1),(names[1],0)),((names[2],1),))
D,n=rename(C);assert n==names and width(D)==3
for w in assignments(3):
    d=dict(zip(n,w))
    assert Q.val(enc(D),mark(w))==all(any(d[v]==b for v,b in c) for c in C)
# Check exponent absorbed before input (numeric controls only; exact paid capped clock proven prior).
nclock=0
for a,k,d,L,C in itertools.product(range(2,7),range(1,4),range(1,4),range(1,6),range(1,4)):
    b=a**k;T=b**d;S=C*(T+(a-2)+L)**C;newd=C*(k*d+L+4)
    assert S<=a**newd;nclock+=1
print('raw formulas',len(cases),'3CNF expansion',expanded,'forward Val identities',nf,
      'target assignment projection checks',nrev,'dense gather/scatter Val identities',ndense,
      'large-binary-ID controls',8,'degree bound controls',nclock)
