from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
import random,json
rng=random.Random(1889)

def words(n): return product((0,1),repeat=n)
def val(f,w): return all(any(bool(w[abs(x)-1])==(x>0) for x in c) for c in f)
def raw(f): return json.dumps(f,separators=(',',':')).encode()
def evaluate(s,gates):
    t=list(s)
    for op,a,b in gates:t.append(t[a]&t[b] if op=='AND' else t[a]|t[b])
    return tuple(t[len(s):]),t[-1]
def greedy(allow,gates):
    if not evaluate(allow,gates)[1]:return None
    a=list(allow)
    for i in range(len(a)):
        if a[i]==0:continue
        a[i]=0
        if not evaluate(a,gates)[1]:a[i]=1
    return tuple(a)
def preimage(x): return tuple(tuple(j+1 if b==0 else -(j+1) for j,b in enumerate(y)) for y in words(len(x)) if y!=x)
def formula(ids,seeds,gates):
    r=len(ids);n=len(seeds[0]);f=[]
    for i,target in enumerate(ids):
        start=r+i*n
        # implication selected -> genuine marked preimage, else all zero
        for cl in preimage(seeds[target]):f.append((-(i+1),)+tuple(start+x if x>0 else x-start for x in cl))
        for j in range(n):f.append((i+1,-(start+j+1)))
    gatebase=r+r*n
    for k,(op,a,b) in enumerate(gates):
        cv=lambda z:z+1 if z<r else gatebase+z-r+1
        x,y,z=cv(a),cv(b),gatebase+k+1
        f.extend([(-z,x),(-z,y),(z,-x,-y)] if op=='AND' else [(z,-x),(z,-y),(-z,x,y)])
    f.append((gatebase+len(gates),) if gates else (r,))
    return tuple(f),gatebase+len(gates)
def witness(s,ids,seeds,gates):
    n=len(seeds[0]);return tuple(s)+tuple(bit for b,i in zip(s,ids) for bit in (seeds[i] if b else (0,)*n))+evaluate(s,gates)[0]
def less(f,w):
    n=len(w);sel=tuple(range(n+1,2*n+1));g=list(f)+[sel]
    for i,s in enumerate(sel):
        if not w[i]:g.append((-s,));continue
        g.append((-s,-(i+1)))
        for j in range(i):g.append((-s,j+1 if w[j] else -(j+1)))
    return tuple(g)
def lift_less(z,w):
    j=next(i for i,(a,b) in enumerate(zip(z,w)) if a!=b)
    assert z[j]==0 and w[j]==1
    return z+tuple(int(i==j) for i in range(len(w)))
size=positive=negative=targets=rawchecks=table_entries=0
for _ in range(25):
    seeds=list(words(2));rng.shuffle(seeds)
    sk=Ed25519PrivateKey.generate();pk=sk.public_key()
    for k in range(1,4):
        oldtable={}
        for stage in range(2):
            table={}
            for i in range(k,4):
                for j in range(4):
                    ids=(i,j,(i+j)%4) if (i+j+stage)%2 else (i,j)
                    # Stage 1 source terms depend on prior real token bytes as data.
                    op='AND' if (stage==0 and (i+j)%2==0) or (stage==1 and oldtable[i,j][0][0]%2==0) else 'OR'
                    gates=[(op,0,1)]
                    if len(ids)==3:gates.append(('OR' if op=='AND' else 'AND',2,3))
                    f,n=formula(ids,seeds,gates)
                    allow=tuple(int(t>=k) for t in ids);a=greedy(allow,gates)
                    ambient=sorted(witness(s,ids,seeds,gates) for s in words(len(ids)) if evaluate(s,gates)[1])
                    allowed=[z for z in ambient if all(not b or i0>=k for b,i0 in zip(z,ids))]
                    assert (a is None)==(not allowed)
                    if stage==0:
                        exhaustive=[z for z in words(n) if val(f,z)]
                        assert sorted(exhaustive)==ambient;rawchecks+=2**n
                    if a is None:
                        signed=f;negative+=1
                        bad=ambient
                    else:
                        w=witness(a,ids,seeds,gates);assert w==min(allowed) and val(f,w)
                        signed=less(f,w);positive+=1
                        bad=[z for z in ambient if z<w]
                        for z in bad:assert val(signed,lift_less(z,w))
                    for z in bad:
                        hidden=[t for bit,t in zip(z,ids) if bit and t<k];assert hidden;targets+=1
                    sig=sk.sign(raw(signed));pk.verify(sig,raw(signed))
                    table[i,j]=(sig,signed);table_entries+=1
                    size+=1
            oldtable=table
print(f'{size} actual signed compound table entries, {positive} MIN and {negative} NEG; {targets} hidden-prefix counterexample projections')
print(f'{rawchecks} exhaustive actual raw-CNF assignment checks; {table_entries} exact Ed25519 token verifications across two dependent stages')
print('Toy finite preimage permutation; actual nonstandard safety and uniform all-tuples simulation are external conditional paper proof.')
