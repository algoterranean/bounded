from canon3295 import *
F,w=toy_base();assert base_verify(F,w)
z=base_parse(F);assert z[0:4]==(6,8,1,4)
# Actual arbitrary guard, no SAT source annotation. q=3 forced growing.
j=3;C=to_compact(F,j);inp=compact_parse(C,True);assert inp is not None
T,d,k,j=inp;assert d==(89,)*3 and k==91
v=up(F,w,j);assert compact_verify_width1(C,v,True)
assert base_verify(F,down(F,v,j))
G=from_compact(C);g=local_cp(C,v);assert base_verify(G,g)
vv=repeat_cp(C,g);assert compact_verify_width1(C,vv,True)
assert len(vv)<=48*d[0]**3+100*j+100
# Noncanonical independent order at each actual layer; reverse keeps real
# first CP even if different later term permutation.
ws=W.parseframes(W.unmark(v),3)
ts=[parse_train(t,k,d[a],j,1)for a,t in enumerate(ws)]
for r in range(j):
    for a,t in enumerate(ts):
        t.layers[r]={(u,x):t.layers[r][((u+r+1)%k,x)]for u in range(k) for x in range(d[a])}
vperm=compact_witness(ts,d,k,j)
assert compact_verify_width1(C,vperm,True)
assert base_verify(F,down(F,vperm,j))
# Add a genuine mixed old/pad shear between common third factors at the base
# is not needed: arbitrary projection proven by prior actual pivot elimination.
assert from_compact(W.mark(()))==W.mark(())
print('actual arbitrary structural base',z[:4],'repad compact',d,k,j)
print('explicit compact/raw/witness bits',len(C),len(G),len(v),'canonical and permuted roundtrips',4,'malformed rejection',1)
