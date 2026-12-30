"""Native raw-codec threshold receipt with independent genuine local circuit predicates.
The small test f is a toy gate map, NOT claimed OWF. Oracle secrets drive exposures
only in the fixture, not in the teacher's actual algorithm.
"""
from pathlib import Path
import importlib.util,sys,random,itertools
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1843)
class Circuit:
    def __init__(self): self.n=0; self.cnf=[]; self.ops=[]
    def alloc(self,num=1):
        i=self.n;self.n+=num
        return list(range(i,i+num))
    def const(self,b):
        z=self.alloc()[0];self.cnf.append(((z,b),))
        self.ops.append((z,(),(b,)))
        return z
    def gate(self,x,y,table):
        z=self.alloc()[0]
        for v,w in itertools.product(range(2),repeat=2):
            # x=v, y=w forces z=table[2*v+w].
            self.cnf.append(((x,1-v),(y,1-w),(z,table[2*v+w])))
        self.ops.append((z,(x,y),table))
        return z
    def evaluate(self,word):
        full=[0]*self.n
        for i,b in word.items():full[i]=b
        for z,args,table in self.ops:
            full[z]=table[2*full[args[0]]+full[args[1]]] if args else table[0]
        return full
    def raw(self):return a.encode(tuple(self.cnf))

def fmap(B,x):
    # Fixed simple, noncryptographic test circuit; some inputs may collide.
    XOR=(0,1,1,0);AND=(0,0,0,1)
    return [B.gate(x[j],x[(j+1)%len(x)],XOR if j%2==0 else AND)
            for j in range(len(x))]

def threshold(B,x,k):
    # Exact dynamic-programming monotone recurrence for at least j of prefix.
    AND=(0,0,0,1);OR=(0,1,1,1)
    yes=B.const(1);no=B.const(0);row=[yes]+[no]*(k+1)
    for bit in x:
        row=[yes]+[B.gate(row[j],B.gate(bit,row[j-1],AND),OR)
                  for j in range(1,k+2)]
    return row[k],row[k+1]

def fixture(m,n,k,secrets):
    Fs=[];builders=[];targets=[]
    for sec in secrets:
        c=Circuit();x=c.alloc(n);y=fmap(c,x)
        w=c.evaluate(dict(zip(x,sec)));target=tuple(w[t] for t in y)
        c.cnf.extend(((t,b),) for t,b in zip(y,target))
        G=c.raw(); assert a.verify(G,a.mark(w))
        Fs.append(G);builders.append((c,x));targets.append(target)
    B=Circuit();t=B.alloc(m);xs=[]
    for i in range(m):
        x=B.alloc(n);xs.append(x);y=fmap(B,x)
        B.cnf.extend(((t[i],0),(v,b)) for v,b in zip(y,targets[i]))
        B.cnf.extend(((t[i],1),(v,0)) for v in x)
    lo,hi=threshold(B,t,k); B.cnf.extend([((lo,1),),((hi,0),)])
    F=B.raw();assert a.parse(F)==tuple(B.cnf)
    assert all(a.parse(G)==tuple(c.cnf) for G,(c,x) in zip(Fs,builders))
    def lift(S,retained):
        assert len(S)==k and len(set(S))==k
        d={t[i]:int(i in S) for i in range(m)}
        for i,x in enumerate(xs):
            word=retained[i] if i in S else (0,)*n
            d.update(zip(x,word))
        w=a.mark(B.evaluate(d));assert a.verify(F,w)
        return w
    def project(W,i):
        assert a.verify(F,W) and W[t[i]]==1
        w=tuple(W[x] for x in xs[i]);c,x=builders[i]
        g=a.mark(c.evaluate(dict(zip(x,w))))
        assert a.verify(Fs[i],g)
        return w
    return F,Fs,t,xs,lift,project

def message(G,R): return len(G).to_bytes(8,'big')+bytes(G)+R

rawbits=signed=promotions=refinements=projected=final_lifts=cuts=mask_checks=0
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
for rep in range(36):
    m=rng.randrange(4,14);n=rng.randrange(3,8);k=m//2
    secrets=[tuple(rng.randrange(2) for _ in range(n)) for _ in range(m)]
    F,Gs,t,xs,lift,project=fixture(m,n,k,secrets)
    rawbits+=len(F)+sum(len(G) for G in Gs)
    # Root-signed exposed formula; refine independently of its witness.
    R=rng.randbytes(32);sig=sk.sign(message(F,R));pk.verify(sig,message(F,R))
    signed+=1
    root_w=lift(tuple(range(k)),secrets);assert a.verify(F,root_w)
    del root_w
    # The actual retained receipt is solely a deterministic function of F layout:
    # the m atom CNFs and threshold circuit, not all possible selected k-subsets.
    refinements+=1
    fuel=m+1;remaining=fuel-1;assert remaining==m
    retained={}
    while len(retained)<k:
        unknown=[i for i in range(m) if i not in retained]
        D=unknown[:m-k+1];assert len(D)==m-k+1
        assert m-len(D)==k-1
        # Test exact negative cut on all possible size-k masks, without
        # materializing them in receipt state or in the proof algorithm.
        for S in itertools.combinations(range(m),k):
            assert any(i in D for i in S);mask_checks+=1
        active=[]
        for i in D:
            nonce=rng.randbytes(32);sig=sk.sign(message(Gs[i],nonce))
            pk.verify(sig,message(Gs[i],nonce));active.append((i,nonce,sig))
        signed+=len(active);cuts+=1
        # Fixture's adversarial legal exposure: any mask; it must hit D.
        S=rng.sample(range(m),k);w=lift(S,secrets)
        i=next(i for i in D if i in S)
        p=project(w,i);projected+=1;assert i not in retained
        # Exclusively retain n input bits; all gate and global payload removed.
        retained[i]=p;assert len(p)==n
        del w,active
        remaining-=1;promotions+=1
        assert remaining==m-len(retained)
    result=lift(tuple(sorted(retained)),retained)
    assert a.verify(F,result);final_lifts+=1
print('threshold fixtures:',refinements,'native raw bits:',rawbits)
print('signed/erased tokens:',signed,'solved leaf promotions:',promotions,'negative cuts:',cuts)
print('all possible k-mask intersection checks:',mask_checks,'actual projections:',projected,'final actual lifts:',final_lifts)
# Independent weighted cut optimum, including solved subset P. all-positive.
tests=0
for m in range(1,11):
  for k in range(1,m+1):
    for p in range(k):
      u=m-p;costs=[rng.randrange(1,50) for _ in range(u)]
      d=m-k+1
      optimal=sorted(costs)[d-1]
      best=min(max(costs[j] for j in D) for D in itertools.combinations(range(u),d))
      assert optimal==best;tests+=1
print('weighted threshold cut exact optimum fixtures:',tests)
