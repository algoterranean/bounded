"""Two-copy literal compressed-tag collision receipt; mixed arithmetic budget."""
from controls import *
def tag_collision(E,r,n2,n3,tag_bits):
    w=n2+2*n3;c=Compiler(r+2*w)
    c.system(E,args_for(r,n2,n3,r),r,n2);first=len(c.F)
    c.system(E,args_for(r,n2,n3,r+w),r,n2)
    # Fixed actual deterministic tag is projection onto selected hidden digit bits.
    for j in tag_bits:
        x=r+j;y=r+w+j
        c.F.extend([[(x,0),(y,1)],[(x,1),(y,0)]])
    dif=[c.xor(r+j,r+w+j) for j in range(w)]
    c.F.append([(d,1) for d in dif])
    return c,c.finish(),first
def verify_tag(E,r,n2,n3,tag,F,G,proof):
    if min(n2,n3)<1 or r<0 or len(set(tag))!=len(tag) or any(i<0 or i>=n2+2*n3 for i in tag):return False
    k,j=budgets(E,r,n2,n3)
    if 2**len(tag)>=2**k*3**j:return False
    if source(E,r,n2,n3)[1]!=F or tag_collision(E,r,n2,n3,tag)[1]!=G:return False
    return check_er_native(G,proof)
neg=[linear(2,[0,1,2]),linear(2,[0,1,2],1),linear(3,[3,4])]
_,F=source(neg,0,3,2)
tag=(0,1);cc,G,first=tag_collision(neg,0,3,2,tag)
proof=first_copy_er(G,first)
assert proof is not None and verify_tag(neg,0,3,2,tag,F,G,proof)
assert not verify_tag(neg,0,3,2,(0,1,2),F,G,proof) # 8 >= 6, even with valid ER proof not accepted
pos=[linear(2,[0,1]),linear(3,[2,3])]
cc,Gp,_=tag_collision(pos,0,2,2,tag)
pairs=[ext_bits(a+b,0,2) for a in product((0,1),repeat=2) for b in product(range(3),repeat=2) if holds(pos,a+b)]
aa,bb=next((a,b) for a,b in combinations(pairs,2) if [a[i] for i in tag]==[b[i] for i in tag])
assert Q.val(Gp,Q.mark(cc.extend(aa+bb)))
print("two-copy compressed tag receipt",len(F),"source bits",len(G),"collision bits",len(proof),"ER proof bits; cap 4, product 6")
print("oversized 3-bit tag rejected; on positive 6-fiber actual equal-tag distinct-pair witness verified.")
