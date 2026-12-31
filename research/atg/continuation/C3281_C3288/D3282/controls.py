from width import *
from random import Random
rng=Random(3282)
raw=tuple(N.encode_formula([]))
def letters(p,sig):
    # Actual canonical first-factor alphabet; select real 0 and1 letters.
    a0=next((t,x)for t in range(2)for x in range(p.a0)if not canonical_base_bit(p,sig,(t,x)))
    a1=next((t,x)for t in range(2)for x in range(p.a0)if canonical_base_bit(p,sig,(t,x)))
    return a0,a1
for j in (4,31):
    p=Plan(raw,j);s=p.eval(());A=letters(p,s)
    maps=[[lambda a,r=r,t=t:A[(A.index(a)+(r+t)%2)%2]for r in range(j)]for t in range(3)]
    def final(c,r,v):return c.add(r,'xor',c.add(r,'and',v[0],v[1]),c.add(r,'not',v[2]))
    C,out=probe_code(p,s,maps,A,final);T,live=C.compile(out,3)
    refs=[canonical_probe(p,s,0,m,A)for m in maps]
    H=xor(had(refs[0],refs[1]),neg(refs[2]))
    words=list(product(A,repeat=j))if j==4 else [tuple(rng.choice(A)for _ in range(j))for _ in range(100)]
    for w in words:
        assert C.eval(w,out)==T.eval(w)==H.eval(w)
    print('actual canonical gate schedule j',j,'frontier',max(map(len,live)),'width',max(T.widths),'words',len(words),flush=True)
# Separated-half equality lower bound computed on actual binary pair of
# canonical first-factor letters, even though each individual probe width1.
for h in range(1,7):
    j=2*h;p=Plan(raw,j);s=p.eval(());A=letters(p,s)
    C,o=equality_code(p,s,A,A[1])
    # Direct matrix equality output; actual code evaluation for every pair.
    words=list(product(A,repeat=h));rows=[]
    for x in words:
        row=sum(C.eval(x+y,o)<<k for k,y in enumerate(words))
        rows.append(row)
    assert rank(rows)==2**h and all(x==1<<i for i,x in enumerate(rows))
    # Compile actual source live-frontier only for small h; final program
    # above retains all probe bits in naive schedule.
    if h<=2:
        T,live=C.compile(o)
        assert all(T.eval(x+y)==int(x==y)for x,y in product(words,repeat=2))
    print('actual cut equality h',h,'rank',rank(rows),'gate count',len(C.g),flush=True)
# Exact marginal over an explicit digit-local extra choice: sum of paired
# canonical label XOR auxiliary bit values, never unbounded implicit sum.
A=((0,0),(0,1),(1,0),(1,1));T=scalar(A,[lambda a:a[0]^a[1],lambda a:a[0]&a[1]])
M=marginal(T,(0,1),[{x:[(x,0),(x,1)]for x in (0,1)}]*2)
for x,y in product((0,1),repeat=2):
    assert M.eval((x,y))==sum(T.eval(((x,u),(y,v)))for u,v in product((0,1),repeat=2))%2
print('four exact local contraction words',flush=True)
p=Plan(raw,1);s=p.eval(())
full=tuple(product(range(p.k),range(p.n)))
# Every physically possible actual base letter, one CP read; bounded
# width certificate verified on the whole actual guarded base alphabet.
C,o=probe_code(p,s,[[lambda a:a]],full,lambda c,r,v:v[0])
T,live=C.compile(o,1)
R=canonical_probe(p,s,0,[lambda a:a],full)
assert all(T.eval((a,))==R.eval((a,))==canonical_base_bit(p,s,a)for a in full)
a0,a1=letters(p,s)
S=substitute(R,(0,1),[lambda a:(a0,a1)[a]])
assert S.eval((0,))==0 and S.eval((1,))==1
print('full actual guarded base alphabet',len(full),'exact compiled bits width',max(T.widths),'digit substitution 2',flush=True)
p=Plan(raw,4);s=p.eval(());a0,a1=letters(p,s);C,o=equality_code(p,s,(a0,a1),a1)
try:C.compile(o,1);raise AssertionError('incorrect low frontier accepted')
except ValueError:pass
print('false frontier certificate rejected',1,flush=True)
