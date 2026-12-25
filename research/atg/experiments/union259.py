"""Finite controls for G259: two TT orders and explicit union contraction."""
from itertools import product
from random import Random
rng=Random(259)
# Build two path trains with bond size 2. Evaluate products and prefix cuts by
# frontier assignment enumeration, irrespective of the order of variables.
def fact(tr, x):
    order, mats=tr
    v=[1]
    for j,i in enumerate(order):
        M=mats[j][x[i]]
        v=[sum(v[a]*M[a][b] for a in range(len(v))) for b in range(len(M[0]))]
    return v[0]
def joint(trs, order, fixed):
    # edge indexed by train id, then left site position.
    links={}
    for t,(o,ms) in enumerate(trs):
        for j in range(len(o)-1):
            links[t,j]=(o[j],o[j+1],len(ms[j][0][0]))
    active=[]
    F={():1}
    S=set()
    for i in order:
        new=sorted(e for e,(a,b,n) in links.items() if (a in S|{i}) != (b in S|{i}))
        allkeys=sorted(set(active)|set(new))
        G={}
        for vals in product(*(range(links[e][2]) for e in allkeys)):
            V=dict(zip(allkeys,vals)); old=tuple(V[e] for e in active)
            for x in ([fixed[i]] if i in fixed else [0,1]):
                y=F.get(old,0)
                for t,(o,ms) in enumerate(trs):
                    j=o.index(i)
                    a=V[t,j-1] if j else 0
                    b=V[t,j] if j+1<len(o) else 0
                    y*=ms[j][x][a][b]
                z=tuple(V[e] for e in new)
                G[z]=G.get(z,0)+y
        F=G;active=new;S.add(i)
    return F.get((),0)
count=0
for m in range(2,6):
 for z in range(18):
  trs=[]
  for t in range(2):
   o=list(range(m));rng.shuffle(o);ms=[]
   for j in range(m):
    a=1 if not j else 2;b=1 if j==m-1 else 2
    ms.append([[[rng.randrange(2) for _ in range(b)] for _ in range(a)] for _ in range(2)])
   trs.append((o,ms))
  o=list(range(m));rng.shuffle(o)
  fix={i:rng.randrange(2) for i in o[:rng.randrange(m+1)]}
  actual=sum(fact(trs[0],x)*fact(trs[1],x) for x in product((0,1),repeat=m) if all(x[i]==b for i,b in fix.items()))
  assert actual==joint(trs,o,fix)
  count+=1
for _ in range(45):
 n=3; clauses=[[(rng.randrange(n),rng.randrange(2)) for j in range(3)] for k in range(3)]
 used=set(i for c in clauses for i,s in c)
 sat=sum(all(any(x[i]==s for i,s in c) for c in clauses) for x in product((0,1),repeat=n))
 occ=0
 for x in product((0,1),repeat=9):
  consistent=all(x[a]==x[b] for a in range(9) for b in range(a) if clauses[a//3][a%3][0]==clauses[b//3][b%3][0])
  if consistent and all(any(x[3*j+l]==s for l,(i,s) in enumerate(c)) for j,c in enumerate(clauses)):occ+=1
 assert occ*2**(n-len(used))==sat
print('G259 union frontier',count,'occurrence checks',45)
