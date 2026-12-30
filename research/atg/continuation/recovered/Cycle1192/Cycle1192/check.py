from itertools import product
from math import comb

def feat(x, mons):
    return sum(1<<j for j,m in enumerate(mons) if x&m==m)

def rk(rows):
    base={}
    for x in rows:
        while x:
            k=x.bit_length()-1
            if k in base: x^=base[k]
            else:
                base[k]=x
                break
    return len(base)

support_checks=0
for n in range(1,5):
    N=1<<n
    for t in range(n+1):
        mons=[m for m in range(N) if m.bit_count()<=t]
        f=[feat(x,mons) for x in range(N)]
        acc=[0]*(1<<N)
        for mask in range(1,1<<N):
            l=mask&-mask
            acc[mask]=acc[mask^l]^f[l.bit_length()-1]
            if acc[mask]==0:
                assert mask.bit_count()>=1<<(t+1)
            support_checks+=1

closure_checks=0
for n in range(1,4):
    N=1<<n
    for t in range(n+1):
        mons=[m for m in range(N) if m.bit_count()<=t]
        f=[feat(x,mons) for x in range(N)]
        for mask in range(1,1<<N):
            S=[f[x] for x in range(N) if mask>>x&1]
            rank=rk(S)
            if mask.bit_count()+1 < 1<<(t+1):
                for y in range(N):
                    if not mask>>y&1:
                        assert rk(S+[f[y]])>rank
                        closure_checks+=1

sharp=[]
for D,k in [(1,1),(1,2),(1,4),(2,1),(2,2),(2,3),(4,1)]:
    b=2*D-1
    n=b*k
    N=1<<n
    def g(x):
        return sum((((x>>(i*b))&((1<<b)-1)).bit_count()>=D)<<i for i in range(k))
    W=[x for x in range(N) if g(x)]
    assert len(set(map(g,W)))==2**k-1
    # Degree D*k-1: every monomial feature independent on W.
    mons=[m for m in range(N) if m.bit_count()<D*k]
    assert rk(feat(x,mons) for x in W)==len(mons)
    # At D*k, the product of complements of the block majority vanishes on W.
    mons2=[m for m in range(N) if m.bit_count()<=D*k]
    assert rk(feat(x,mons2) for x in W)<len(mons2)
    sharp.append((D,k,n,len(W),len(mons)))

cycle_checks=0
for n in [1,2,3]:
    for g in product(range(n),repeat=n):
      for dec in product(range(n),repeat=n):
        for mask in range(1,1<<n):
          W={i for i in range(n) if mask>>i&1}
          S={g[w] for w in W}
          if not all(dec[u] in W for u in S): continue
          cert=[]
          for u in range(n):
            path=[u]
            for j in range(1,len(S)+1):
              a=path[-1]
              if dec[a] not in W: break
              z=g[dec[a]]
              if z==u:
                if u==min(path): cert.append(u)
                break
              path.append(z)
          assert cert and set(cert)<=S and len(cert)<=len(S)
          cycle_checks+=1
print('dual moment support masks:',support_checks)
print('strict separator span controls:',closure_checks)
print('exact sharp block instances (D,k,n,|W|,rank):',sharp)
print('canonical finite-cycle checks:',cycle_checks)
