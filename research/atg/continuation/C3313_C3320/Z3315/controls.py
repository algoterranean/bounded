from table_cook import *
from trees import *
# Actual normalized proof-line corpus, all 19 tags (no soundness claims).
f=EQ(V(0),Z);g=EQ(V(1),S(Z));h=EQ(ADD(V(0),Z),V(0))
init=[(7,(Z,)),(0,(EQ(Z,Z),))]
seq=init+[(6,(0,1))]
seq+=[(0,(f,)),(1,(f,g)),(2,(f,g,h)),(3,(f,)),(4,(g,)),
      (5,(0,)),(8,(ALL(f),S(Z),ADD(Z,Z))),(9,(0,)),
      (10,(f,)),(11,(0,)),(12,(ALL(g),S(V(0)))),
      (13,(f,g)),(14,(f,g)),(15,(ALL(f),V(0))),
      (16,(f,)),(17,(g,)),(18,(f,g))]
ls=finish(seq);assert set(tag for tag,_,_ in ls)==set(range(19))
for i,x in enumerate(ls):
    assert verify(ls[:i+1],x[2])
    bad=list(ls[:i+1]);bad[-1]=(x[0],x[1],NEG(x[2]))
    assert not verify(bad,NEG(x[2]))
print('all nineteen actual normalized tree rule tags',len(ls),'tamper rejects',len(ls),flush=True)
R=Receipt()
for row in ls[:1]:R.add(*row)
C=Compiler(len(R.nodes),0,len(R.ps),EQ(Z,Z));bits=R.bits(C)
a=C.C.eval(bits)
print('actual bounded syntax table dimensions',C.n,C.t,C.p,'gates',C.C.next,'clauses',len(C.C.clauses),flush=True)
assert all(any(a[i]==sign for i,sign in cl) for cl in C.C.clauses)
off=C.n*(1+3*C.q)+(1+4*C.q)
bad=list(bits);bad[off]^=1
vv=C.C.eval(bad);assert not all(any(vv[i]==sign for i,sign in cl)for cl in C.C.clauses)
# Native specialization to the same actual receipt with ONLY output-ref LSB
# left free (avoids physically materializing the billion-bit unary names).
fixed={i:v for i,v in enumerate(bits)if i!=off}
U=Compiler(C.n,C.t,C.p,EQ(Z,Z),fixed)
raw=N.encode_formula(U.C.clauses)
assert N.raw_verify(raw,U.C.eval((bits[off],)))
assert not N.raw_verify(raw,U.C.eval((1-bits[off],)))
print('actual native specialized theorem receipt raw bits',len(raw),'Val bits',U.C.next,flush=True)
# Same actual receipt with contradiction target; specialized native check.
D=Compiler(R.nodes.__len__(),0,R.ps.__len__(),fixed=fixed)
assert not N.raw_verify(N.encode_formula(D.C.clauses),D.C.eval((bits[off],)))
print('actual normalized theorem receipt target-contradiction reject, output tamper reject',2,flush=True)
# Semantic controls of a capture-avoiding quantified substitution receipt.
s=finish([(12,(ALL(EQ(V(1),V(0))),S(V(0))))])
r=Receipt();r.add(*s[0]);z=Compiler(len(r.nodes),len(r.ts),len(r.ps),s[0][2])
v=z.C.eval(r.bits(z))
assert all(any(v[i]==sign for i,sign in cl)for cl in z.C.clauses)
print('quantifier capture-avoiding substitution circuit',len(r.nodes),len(r.ts),z.C.next,len(z.C.clauses),flush=True)
assert decode_receipt(C,bits,EQ(Z,Z))==ls[:1]
assert decode_receipt(C,bits) is None
assert decode_receipt(z,r.bits(z),s[0][2])==s
print('independent expanded syntax projections',3,flush=True)
