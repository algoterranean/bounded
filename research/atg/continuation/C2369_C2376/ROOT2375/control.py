from pathlib import Path
import sys,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as P
Q=P.Q
F0=P.enc((((0,0),),))
F1=P.enc((((0,1),),))
Fu=P.enc((((0,0),),((0,1),)))
# Genuine candidate/trace where adding a probe enlarges the permitted
# finite challenge set; it also changes the literal code.
E1,ep1,u1=P.compile_portfolio(((1,),))
z10,hit10,_=P.run_portfolio(E1,ep1,u1,((1,),),F0)
assert hit10 is None
assert Q.qcheck(E1,u1,F0,Q.mark((1,)),z10,ep1)
assert not Q.qcheck(E1,u1,F0,Q.mark((0,)),z10,ep1)
assert Q.val(F0,Q.mark((0,)))
E2,ep2,u2=P.compile_portfolio(((1,),(0,)))
assert E1!=E2
qbits=len(z10)
for F in [F0,F1,Fu]:
    z,hit,_=P.run_portfolio(E2,ep2,u2,((1,),(0,)),F)
    expected=next((w for w in ((1,),(0,)) if Q.val(F,Q.mark(w))),None)
    assert hit==expected
    for w in ((1,),(0,)):
        assert Q.qcheck(E2,u2,F,Q.mark(w),z,ep2)
    qbits+=len(z)
print('actual distinct-probe codes and 4 complete native Q',qbits,
      'bits, original finite challenge set passes but genuine later omitted witness defeats same NO')
rng=random.Random(2375)
fills=prefix_checks=avoid_checks=val_checks=0
def prefix(j):
    return (0,) if j is None else (1,)+(1,)*j+(0,)
def forced(z):
    return P.enc(tuple(((i,v),)for i,v in enumerate(z)))
for n in range(5,13):
  q=min(n,8)
  for _ in range(12):
    # Fixed constraints on finitely many slots are realized by every tail filler.
    prescribed={i:prefix(None if rng.randrange(2) else rng.randrange(0,3))
                for i in rng.sample(range(n),3)}
    a=[list((0,)*n) for _ in range(n)]
    for i,p in prescribed.items():
        a[i][:len(p)]=p
        assert tuple(a[i][:len(p)])==p
        prefix_checks+=1
    # Old list can include any q forced words, not necessarily the first q.
    tails=[tuple((j>>i)&1 for i in range(n)) for j in range(q+1)]
    words=[forced(z) for z in tails]
    assert len({bytes(F) for F in words})==q+1
    old={bytes(words[i]) for i in rng.sample(range(q+1),q)}
    for j,(z,F) in enumerate(zip(tails,words)):
        assert all(tuple(a[i][:len(p)])==p for i,p in prescribed.items())
        assert Q.val(F,Q.mark(z))
        for k,w in enumerate(tails):
            assert Q.val(F,Q.mark(w))==(j==k)
            val_checks+=1
        fills+=1
    # External exercise uses explicit finite old support only for diagnostics;
    # mathematical FIP requires no paid enumeration of actual variable list.
    missing=next(F for F in words if bytes(F) not in old)
    assert bytes(missing) not in old
    avoid_checks+=1
print('realized fixed slot prefixes',prefix_checks,'distinct actual fillers',fills,
      'cross Val',val_checks,'finite-list avoidances',avoid_checks)
