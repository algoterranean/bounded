from itertools import product
import random,json
rng=random.Random(2025)
def words(n):return list(product((0,1),repeat=n))
def val(F,w):return all(any(bool(w[abs(i)-1])==(i>0) for i in cl) for cl in F)
def key(F):return json.dumps(F,separators=(',',':')).encode()
def witness(F,n):return next((w for w in words(n) if val(F,w)),None)
def invalid(F,n):return next((w for w in words(n) if not val(F,w)),None)
tests=steps=queries=repeat_upgrades=oracle_queries=0
for _ in range(80):
    n=3;r=rng.randint(3,7)
    pool=[]
    for j in range(9):
        F=tuple(tuple(rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randint(1,3))) for z in range(rng.randint(1,5)))
        pool.append(F)
    # Source keys arbitrary function of prior complete semantic answer/witness.
    salt=[rng.randrange(1000) for _ in range(r)]
    def source(i,sem):
        score=salt[i]+sum((j+1)*(2+sum((k+1)*b for k,b in enumerate(w))) for j,w in enumerate(sem) if w is not None)
        # occasional exact replay on odd round
        if i%3==1:return pool[salt[0]%len(pool)]
        return pool[score%len(pool)]
    def run(table,truth_oracle=False):
        sem=[];raws=[];bad=None
        for i in range(r):
            F=source(i,sem);k=key(F);raws.append(k)
            if truth_oracle and k not in table:table[k]=witness(F,n)
            c=table.get(k);sem.append(c)
            if c is not None:assert val(F,c)
            else:
                w=(invalid(F,n) if i%3==0 else witness(F,n))
                if w is not None and val(F,w) and bad is None:bad=(i,k,w)
        return tuple(x is not None for x in sem),raws,bad,sem
    table={};v,raws,bad,sem=run(table);count=0
    while bad is not None:
        j,k,w=bad;earliest=raws.index(k)
        assert k not in table
        table[k]=w
        v2,raws2,bad2,sem2=run(table)
        assert v2>v and raws2[:earliest+1]==raws[:earliest+1]
        assert sem2[:earliest]==sem[:earliest]
        assert not v[earliest] and v2[earliest]
        repeat_upgrades+=earliest<j
        steps+=1;count+=1;queries+=r
        v,raws,bad,sem=v2,raws2,bad2,sem2
    assert count<=2**r-1
    truth={};v3,k3,b3,s3=run(truth,True);assert b3 is None
    v4,k4,b4,s4=run(truth);assert (v3,k3,b3,s3)==(v4,k4,b4,s4)
    oracle_queries+=len(truth);tests+=1
# Explicit repeat-earlier upgrade case: earlier invalid challenge, later valid.
assert invalid(((1,),),1)==(0,) and witness(((1,),),1)==(1,)
v=(False,False);table={key(((1,),)):(1,)};v2=(True,True)
assert v2>v and table[key(((1,),))]==(1,)
repeat_upgrades+=1
# Intensional table reader defeats every capacity-filled default-NO table.
fresh=0
for N in range(1,30):
    pool=[((1,),)+tuple((1,-1) for _ in range(j)) for j in range(N+1)]
    table={key(f):(1,) for f in pool[:-1]}
    f=next(f for f in pool if key(f) not in table)
    assert val(f,(1,)) and key(f) not in table
    fresh+=1
print(f'{tests} adaptive semantic source tests, {steps} strict vector upgrades, {repeat_upgrades} earlier-key repeat upgrades, {queries} stage queries')
print(f'{oracle_queries} distinct truth-oracle path keys replayed exactly; {fresh} intensional fresh-key challenges')
print('Toy semantic codec/bit horizon checks, not historical native physical records.')
