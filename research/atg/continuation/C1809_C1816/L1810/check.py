import random, struct
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
rng=random.Random(1810)
# Actual tiny literal DIMACS-style bit gadgets with exact unique codes.
def gadget(s,contra):
    bits=''.join(f'{b:08b}' for b in s)
    rows=['1 0', '-1 0'] if contra else ['1 0']
    rows.extend(f'{i+2 if b=="1" else -(i+2)} 0' for i,b in enumerate(bits))
    return f'p cnf {len(bits)+1} {len(rows)}\n'+'\n'.join(rows)+'\n'
def sat(raw,w):
    return all(any(w[abs(l)-1]==(l>0) for l in map(int,row.split()[:-1])) for row in raw.splitlines()[1:])
# Original insertion-only loop: high root nonce unique low contradictions.
original=set()
for _ in range(12000):
    seed=rng.randbytes(16); raw=gadget(seed,True)
    assert raw not in original and '\n1 0\n-1 0\n' in raw
    original.add(raw)
# Actual signature descriptor for nested readout fixture (not native Cook).
def frame(*parts):return b''.join(struct.pack('>I',len(x))+x for x in parts)
def split(data):
    a=[]
    while data:
        m=struct.unpack('>I',data[:4])[0];assert len(data)>=m+4
        a.append(data[4:m+4]);data=data[m+4:]
    return a
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
def sign(F,R):return frame(F,R,sk.sign(frame(F,R)))
def verify(t):
    F,R,s=split(t);pk.verify(s,frame(F,R));return F,R
root=b'large-readout-descriptor';seen=set();cache={};age=0;promotions=0
for _ in range(1000):
    assert root not in cache
    age+=1;big=sign(root,rng.randbytes(512));cache[root]=(2,age,'N',big)
    seed=verify(big)[1][:16]; F=gadget(seed,False).encode()
    assert F not in seen;seen.add(F)
    bits=''.join(f'{b:08b}' for b in seed);w=[True]+[b=='1' for b in bits];assert sat(F.decode(),w)
    age+=1; small=sign(F,rng.randbytes(128));cache[F]=(1,age,'N',small)
    # t3 root unsafe with actual nested signature payload; promote high at age.
    rb,ra,_,_=cache[root];age+=1;rootword=frame(seed,small);cache[root]=(rb,age,'P',rootword);promotions+=1
    assert F in cache and verify(split(rootword)[1])[0]==F
    # t2 replay exposes small positive key, its older issue age erases newer root witness.
    b,a,_,_=cache[F];age+=1;cache[F]=(b,age,'P',tuple(w));promotions+=1
    for k,(rank,t,*rest) in list(cache.items()):
        if rank>b and t>a:del cache[k]
    assert root not in cache
# Random actual age-bucket digit checks.
agechecks=0
for _ in range(15000):
    n=rng.randrange(1,30); recs=[(rng.randrange(4),i+1,rng.randrange(1,3)) for i in range(n)]
    options=[i for i,r in enumerate(recs) if r[2]==1]
    if not options:continue
    i=rng.choice(options);b,a,_=recs[i]
    base=2*n+1
    def pot(rows):return sum(status*base**(3-rank) for rank,_,status in rows)
    before=pot(recs);new=[]
    for idx,(rank,t,status) in enumerate(recs):
        if idx==i:new.append((rank,n+1,2))
        elif rank>b and t>a:continue
        else:
            assert t<=a or rank<=b
            new.append((rank,t,status))
    assert pot(new)>before;agechecks+=1
print(f'{len(original)} distinct insertion-dummy keys; {len(seen)} genuine signed promotion-dummy keys; {promotions} readout promotions; {agechecks} age/bucket lex controls')
