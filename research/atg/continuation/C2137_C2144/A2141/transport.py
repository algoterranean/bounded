from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2129_C2136/A2133/check.py';s=p.read_text().split('fixtures=')[0];s=s.replace('def prove(n,C,t):','def prove(n,C,t,projection):').replace('d=len(P[6]);M=monomials(d,t);','loc=[tuple(xs(V[j] for j in bits(q)) for q in projection) for V in loc];d=len(projection);M=monomials(d,t);')
D={'__file__':str(p.resolve())};exec(s,D)
def family(m,bad):
 C=[[(1,0)]]
 for i in range(m):
  x=1<<(2*i+1);y=x<<1
  C.extend([[(x,0),(1,1)],[(y,0),(1,1)], ([(x^y,1),(1,1)] if bad and i==0 else [(x^y,0),(x^y,1),(1,1)])])
 return C
for m,b in ((2,0),(2,1),(3,1)):
 C=family(m,b);q=(1,) if b else ();P=D['B'].structure(C);assert len(P[6])==m
 z=D['prove'](2*m+1,C,1,q);assert z[0]==bool(b);print('projected exact original ideal certificate',m,b,z)
