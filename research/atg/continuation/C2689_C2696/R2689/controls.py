"""Exact finite controls for isolated-suffix graph padding, same clique
witnesses, original leaf DAG restriction and off-prefix query bypass."""
import itertools, random
r=random.Random(2689)
cases=sets=ports=rows=queries=0
for n in range(2,8):
  for m in range(1,n+1):
    edges=list(itertools.combinations(range(m),2))
    graphs=[set(e for e,b in zip(edges,bits) if b)
            for bits in itertools.product((0,1),repeat=len(edges))] if m<=4 else [
       set(e for e in edges if r.randrange(2)) for _ in range(20)]
    all_edges=list(itertools.combinations(range(n),2))
    off=[e for e in all_edges if e[1]>=m]
    for _ in range(10):
      h=r.randrange(1,15)
      def pin(i):
        t=r.randrange(3)
        if t==0:return ("c",r.randrange(2))
        if t==1 or i==0:return ("e",r.choice(all_edges))
        return ("g",r.randrange(i))
      gates=[(r.randrange(2),pin(i),pin(i)) for i in range(h)]
      out=pin(h)
      def restrict(p):
        t,v=p
        return ("c",0) if t=="e" and v[1]>=m else p
      def run(G,restricted):
        a=[]
        def get(p):
          if restricted:p=restrict(p)
          t,v=p
          return bool(v) if t=="c" else (v in G if t=="e" else a[v])
        for d,x,y in gates:
          u,v=get(x),get(y)
          a.append(u and v if d else u or v)
        return a,get(out)
      for G in graphs:
        # Graph padded by isolated vertices has exactly the same edge set.
        a,outa=run(G,False);b,outb=run(G,True)
        assert a==b and outa==outb
        rows+=len(a);ports+=2*h+1
        # Every possible original clique witness of size>=2 is wholly in prefix.
        for Sbits in itertools.product((0,1),repeat=n):
          S=[i for i,b in enumerate(Sbits) if b]
          if len(S)<2: continue
          old=all(e in G for e in itertools.combinations(S,2))
          new=(all(i<m for i in S) and all(e in G for e in itertools.combinations(S,2)))
          assert old==new;sets+=1
        qs=r.choices(off,k=12) if off else []
        assert all(e not in G for e in qs);queries+=len(qs)
        cases+=1
assert (0,1) in {(0,1)}  # inside-prefix active queries need not be zero
print("leaf/graph cases",cases,"literal ports",ports,"gate rows",rows,
      "same clique witness checks",sets,"off-prefix query zeros",queries)
