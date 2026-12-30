from itertools import product
from random import Random
rng=Random(1565)
def bits(n):return list(product((0,1),repeat=n))
def le(a,b):return all(x<=y for x,y in zip(a,b))
def val(f,w):return all(any(w[j]==p for j,p in c) for c in f)
def raw(f):
    x=[]
    for cl in f:
        x += [0,0,0]
        for j,p in cl:x += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        x += [0,0,1]
    return tuple(x+[1])
def joinmask(labels,active):return tuple(int(any(t and a[j] for a,t in zip(labels,active)))for j in range(len(labels[0])))
minimal_checks=0;nonminimal_counter=0
for k in range(1,5):
    allm=bits(k)[1:]
    for _ in range(50):
        labels=rng.sample(allm,rng.randrange(1,min(len(allm),8)+1))
        for i,b in enumerate(labels):
            minimal=not any(j!=i and le(a,b) for j,a in enumerate(labels))
            for active in bits(len(labels)):
                sole=tuple(int(j==i) for j in range(len(labels)))
                if minimal:
                    assert (joinmask(labels,active)==b)==(active==sole)
                    minimal_checks+=1
                elif active!=sole and joinmask(labels,active)==b: nonminimal_counter+=1
assert nonminimal_counter
# Encode a truth table predicate on original variables via excluding clauses.
def truth_cnf(n,pred):
    return [[(j,1-bit)for j,bit in enumerate(w)] for w in bits(n) if not pred(w)]
def disjoin(fs,n):
    off=len(fs);clauses=[[(i,1)for i in range(len(fs))]]
    for i,f in enumerate(fs):
        clauses += [[(i,0)]+[(off+j,p)for j,p in cl]for cl in f]
        off += n
    return clauses
threshold_checks=raw_lifts=raw_negative=0
for n in (2,3,4):
  ws=bits(n)
  for _ in range(100):
    # Common original F with disjoint prefix residuals.
    F=[[(rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))]for _ in range(rng.randrange(5))]
    i=rng.randrange(2)
    # Sole-live conditional universe fixture: force first bit to i,
    # retain arbitrary remaining F constraints and ensure some witness.
    if not any(w[0]==i and val(F,w) for w in ws):F=[]
    F=F+[[(0,i)]]
    Rs=[F+[[(0,b)]]for b in (0,1)]
    tab={w:(rng.randrange(3),rng.randrange(16),rng.randrange(16))for w in ws}
    extrema={}
    for c in range(3):
      f=[w for w in ws if val(Rs[i],w) and tab[w][0]==c]
      for j in (1,2):
        if f:extrema[c,j]=(min(f,key=lambda w:tab[w][j]),max(f,key=lambda w:tab[w][j]))
    for _ in range(5):
      entries=[]
      for r in (0,1):
        for c in range(3):
          if rng.randrange(2):entries.append((r,c,rng.randrange(1,3),rng.randrange(2),rng.randrange(17)))
      def pred(w,e):
        r,c,j,d,t=e
        return tab[w][0]==c and (tab[w][j]>=t if d else tab[w][j]<=t)
      expected=any(val(Rs[e[0]],w) and pred(w,e) for e in entries for w in ws)
      winner=None
      for m,e in enumerate(entries):
        r,c,j,d,t=e
        if r==i and (c,j) in extrema:
          w=extrema[c,j][d]
          if pred(w,e):winner=(m,w);break
      assert (winner is not None)==expected
      threshold_checks+=1
      components=[Rs[e[0]]+truth_cnf(n,lambda w,e=e:pred(w,e))for e in entries]
      Q=disjoin(components,n)
      assert raw(Q)[-1]==1
      if winner:
        m,w=winner;z=[int(j==m)for j in range(len(entries))]+[0]*(n*len(entries))
        z[len(entries)+m*n:len(entries)+(m+1)*n]=w
        assert val(Q,z)
        assert val(Rs[entries[m][0]],tuple(z[len(entries)+m*n:len(entries)+(m+1)*n]))
        raw_lifts+=1
      else:
        # Raw guard projection: every component lacks witness.
        assert not any(val(f,w) for f in components for w in ws)
        raw_negative+=1
antichain=0
for d in range(1,9):
    W=[tuple(x for b in u for x in (b,1-b))for u in bits(d)]
    for w in W:
        assert [v for v in W if le(w,v)]==[w]
        antichain+=1
print('minimal-label checks',minimal_checks,'nonminimal obstructions',nonminimal_counter,'extremal tests',threshold_checks,'raw YES lifts',raw_lifts,'raw NO projection cases',raw_negative,'antichain unique tests',antichain)
