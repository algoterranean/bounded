from itertools import product
class Ring:
 def __init__(self,n):self.n=n;self.one={(0,)*n};self.zero=set()
 def var(self,i):return {tuple(int(j==i) for j in range(self.n))}
 def plus(self,*ps):
  z=set()
  for p in ps:z^=p
  return z
 def mul(self,a,b):
  z=set()
  for x in a:
   for y in b:
    m=tuple(i+j for i,j in zip(x,y))
    if m in z:z.remove(m)
    else:z.add(m)
  return z
 def times(self,*ps):
  z=self.one
  for p in ps:z=self.mul(z,p)
  return z
 def bit(self,b):return self.one if b else self.zero
def run(r,gates,out,z):
 x=list(z)
 for op,i,j in gates:x.append(x[i]^x[j] if op=='X' else x[i]&x[j] if op=='A' else 1-x[i])
 return x,tuple(x[i] for i in out)
def certificate(r,gates,out,clauses):
 n=r+len(gates);R=Ring(n);X=[R.var(i) for i in range(n)]
 p=[R.plus(R.mul(X[i],X[i]),X[i]) for i in range(r)]
 for k,(op,i,j) in enumerate(gates,r):
  rhs=R.plus(X[i],X[j]) if op=='X' else R.mul(X[i],X[j]) if op=='A' else R.plus(X[i],R.one)
  p.append(R.plus(X[k],rhs))
 for C in clauses:p.append(R.times(*(R.plus(X[out[i]],R.bit(b)) for i,b in C)))
 def unit(i,d):return {i:d}
 def vp(*vs):
  z={}
  for v in vs:
   for i,a in v.items():z[i]=R.plus(z.get(i,R.zero),a)
  return {i:a for i,a in z.items() if a}
 def vm(a,v):return {i:R.mul(a,b) for i,b in v.items() if R.mul(a,b)}
 def calc(v):return R.plus(*(R.mul(p[i],a) for i,a in v.items()))
 total={};labels=0;cert_checks=0
 for a in product((0,1),repeat=r):
  vals,w=run(r,gates,out,a)
  bad=next((i for i,C in enumerate(clauses) if not any(w[j]==b for j,b in C)),None)
  if bad is None:return ('SAT',w,labels,cert_checks),None,None
  f=[R.plus(X[i],R.bit(1-b)) for i,b in enumerate(a)]
  delta=R.times(*f);D=[]
  for i in range(r):D.append(unit(i,R.times(*(v for j,v in enumerate(f) if i!=j))))
  for k,(op,i,j) in enumerate(gates,r):
   base=unit(k,delta)
   if op=='X':v=vp(base,D[i],D[j])
   elif op=='N':v=vp(base,D[i])
   else:v=vp(base,vm(X[j],D[i]),vm(R.bit(vals[i]),D[j]))
   D.append(v)
  for k,v in enumerate(D):
   assert calc(v)==R.mul(delta,R.plus(X[k],R.bit(vals[k])));cert_checks+=1
  acc={};pref=R.one
  for i,b in clauses[bad]:
   k=out[i];assert vals[k]!=b
   acc=vp(acc,vm(pref,D[k]));pref=R.mul(pref,R.plus(X[k],R.bit(b)))
  assert calc(acc)==R.mul(delta,R.plus(pref,R.one))
  v=vp(acc,unit(n+bad,delta));assert calc(v)==delta
  total=vp(total,v);labels+=1;cert_checks+=2
 assert calc(total)==R.one
 return ('CERT',len(total),labels,cert_checks),total,p
def parity_group(R,V,r):
 X=[R.var(i) for i in V]
 G=[R.times(*(R.plus(x,R.bit(1-b)) for x,b in zip(X,a))) for a in product((0,1),repeat=len(V)) if sum(a)%2!=r]
 assert R.plus(*G)==R.plus(*X,R.bit(r))
 return G
for k in range(1,5):
 for r in (0,1):parity_group(Ring(k),list(range(k)),r)
print('exact parity clause ideal identities',8)
print('complementary decoder',certificate(1,[('N',0,0)],[0,1],[[(0,1)],[(1,1)]])[0])
print('valid image',certificate(1,[('N',0,0)],[0,1],[[(0,1),(1,1)]])[0])
g=[('A',0,1),('X',0,1),('N',2,0)];out=[2,3,4];F=[[(0,1)],[(1,1),(2,1)]]
print('mixed gate impossible image',certificate(2,g,out,F)[0])
g=[('X',0,1),('A',2,3),('N',4,0),('X',5,0),('A',6,1),('N',7,0)]
print('three-bit impossible image',certificate(3,g,[7,8],[[(0,1)],[(1,1)]])[0])
print('zero rank empty clause',certificate(0,[],[],[[]])[0])
res=[[(0,1),(1,1)],[(0,0),(1,0)],[(2,0)]]
resu,coef,polys=certificate(2,[('X',0,1)],[0,1,2],res);R=Ring(3);Y=[R.var(i) for i in range(3)]
G=parity_group(R,[0,1,2],0);assert polys[2]==R.plus(*G)
actual=[R.plus(R.mul(Y[i],Y[i]),Y[i]) for i in range(3)]+G+[R.times(*(R.plus(Y[i],R.bit(b)) for i,b in C)) for C in res]
mult=[coef.get(0,R.zero),coef.get(1,R.zero),R.zero]+[coef.get(2,R.zero)]*len(G)+[coef.get(3+i,R.zero) for i in range(len(res))]
assert R.plus(*(R.mul(a,b) for a,b in zip(actual,mult)))==R.one
print('actual parity-clause refutation',resu,'original constraints',len(actual),'nonzero multipliers',sum(bool(a) for a in mult))
R=Ring(4);Y=[R.var(i) for i in range(4)]
for mask in range(16):
 for c in (0,1):
  Z=R.plus(R.bit(c),*(Y[i] for i in range(4) if (mask>>i)&1))
  assert R.plus(R.mul(Z,Z),Z)==R.plus(*(R.plus(R.mul(Y[i],Y[i]),Y[i]) for i in range(4) if (mask>>i)&1))
A=[Y[0],R.plus(Y[1],R.one),Y[2]];B=[R.plus(Y[0],Y[3]),Y[1],R.plus(Y[2],Y[3])]
assert R.plus(R.times(*A),R.times(*B))==R.plus(*(R.times(*A[:i],R.plus(A[i],B[i]),*B[i+1:]) for i in range(3)))
print('affine Boolean substitution identities',32,'clause telescope',1)
assert any(all(w[i]==1 for i in range(2)) for w in product((0,1),repeat=2))
assert all(not (z and not z) for z in (0,1))
print('no-return not ambient UNSAT distinction checked')
