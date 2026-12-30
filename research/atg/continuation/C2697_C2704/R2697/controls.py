"""Finite combined off-prefix guard/leaf test and transposition controls.
The actual LPV model proofs, not this script, certify nonstandard inputs."""
import itertools,random
r=random.Random(2697)
gc=wc=qc=bc=sc=0
for n in range(2,8):
  E=list(itertools.combinations(range(n),2))
  for m in range(1,n+1):
    em=[e for e in E if e[1]<m]
    off=[e for e in E if e[1]>=m]
    for _ in range(20):
      G={e for e in em if r.randrange(2)}
      a,b=r.sample(range(n),2); p=lambda i: b if i==a else a if i==b else i
      pg={tuple(sorted((p(i),p(j)))) for i,j in G}
      assert all(p(p(i))==i for i in range(n))
      for Sbits in itertools.product((0,1),repeat=n):
        S={i for i,b in enumerate(Sbits) if b}
        ps={p(i) for i in S}
        assert len(ps)==len(S)
        assert all(e in G for e in itertools.combinations(sorted(S),2)) == all(e in pg for e in itertools.combinations(sorted(ps),2))
        wc+=1
      qs=r.choices(off,k=13) if off else []
      assert all(q not in G for q in qs);qc+=len(qs);gc+=1
      h=r.randrange(1,20)
      def pin(i):
        k=r.randrange(3)
        if k==0:return ("c",r.randrange(2))
        if k==1 or not i:return ("e",r.choice(E))
        return ("g",r.randrange(i))
      gates=[(r.randrange(2),pin(i),pin(i)) for i in range(h)]
      def rewrite(x):
        k,v=x
        return (k,tuple(sorted(p(j) for j in v))) if k=="e" else x
      def run(graph,sw):
        vals=[]
        def get(P):
          if sw:P=rewrite(P)
          k,v=P
          return bool(v) if k=="c" else (v in graph if k=="e" else vals[v])
        for d,x,y in gates:
          u,v=get(x),get(y)
          vals.append(u and v if d else u or v)
        return vals
      assert run(G,False)==run(pg,True)
      bc+=h;sc+=h*2
print("prefix graph cases",gc,"swap witness equality/count",wc,
      "forced path zeros",qc,"renamed shared gate rows",bc,"literal source ports",sc)
