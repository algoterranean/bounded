"""Exhaust finite stabilization, transpose and relabeling lemmas in PI-14/16/17."""
from itertools import permutations, product
from collections import Counter
import re, json
tested=0
def runs(s,t):
    return [(r.start(),r.end()) for r in re.finditer('1+',s) if len(r.group())>=t]
def vector(s,t):
    return sorted((b-a for a,b in runs(s,t)),reverse=True)
for L in range(1,10):
    # A 1 is a token 100 and a 0 stands for any other token.
    words=[''.join(x) for x in product('01',repeat=L)]
    for t in range(1,L+2):
        for s in words:
            intervals=runs(s,t)
            guard={-1,L}
            for a,b in intervals:
                guard.update([a-1,b])
            # Add guards only in gaps outside the protected intervals.
            for left,right in zip([0]+[b+1 for a,b in intervals],
                                  [a-1 for a,b in intervals]+[L]):
                cur=left-1
                while right-cur>t:
                    cur=s.rindex('0',cur+1,cur+t+1)
                    guard.add(cur)
            guard-=set([-1,L])
            assert all(s[i]=='0' for i in guard)
            assert len(guard)<=6*(L//t+1)
            free=[i for i in range(L) if i not in guard]
            v=vector(s,t)
            for edits in product('01',repeat=len(free)):
                z=['0']*L
                for i,x in zip(free,edits): z[i]=x
                z=''.join(z)
                u=vector(z,t)
                assert u<=v and (u<v or runs(z,t)==intervals)
                tested+=1
# GF(4) with X^2+X+1, degree <2 polynomial at all four points.
def mul(x,y):
    a=(x if y&1 else 0)^((x<<1) if y&2 else 0)
    return a^(7 if a&4 else 0)
def enc(v):
    out=0
    for x in range(4):
        y=(v&3)^mul(x,v>>2)
        out=(out<<3)|(2*y)|((y&1)^(y>>1))
    return out
dist=min(enc(v).bit_count() for v in range(1,16))
assert dist==6
rows=[sum(((enc(1<<j)>>i)&1)<<j for j in range(4)) for i in range(12)]
loss=[]
for erased in range(1<<12):
    span={0}
    for i,r in enumerate(rows):
        if not (erased>>i)&1: span|={x^r for x in span}
    if len(span)<16: loss.append(erased.bit_count())
assert min(loss)==dist
# Relabel all pairs on 3 points. Conditional on both transformed matrices
# the last relabeling sends 0 uniformly to a wrong endpoint on NO inputs.
perms=list(permutations(range(3)))
def compose(p,q): return tuple(p[x] for x in q)
def inv(p): return tuple(p.index(i) for i in range(len(p)))
count=0
for a,b in product(perms,repeat=2):
    C=Counter()
    for u,v,w in product(perms,repeat=3):
        if u[0]: continue
        x=compose(v,compose(a,inv(u)))
        y=compose(w,compose(b,inv(v)))
        C[x,y,w[0]]+=1
        count+=1
    for x,y,j in product(perms,perms,range(3)):
        hit=(y[x[0]]==j)
        assert C[x,y,j]==(2*hit if b[a[0]]==0 else int(not hit))
print(json.dumps(dict(guarded_completions=tested,erasure_patterns=4096,
    first_rank_loss=dist,rank_deficient=len(loss),relabelings=count),indent=2))
