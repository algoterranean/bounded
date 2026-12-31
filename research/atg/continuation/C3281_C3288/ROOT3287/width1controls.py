from sumtrain import *
# Actual positive source/compact literal roundtrip, no massive j=q allocation.
raw=A.N.encode_formula([]);source=W.mark(raw)
on=compact_sat_map(source,False);cp=compact_sat_up(source,W.mark(()),False)
assert compact_verify_width1(on,cp,False)
assert compact_sat_down_width1(source,cp,False)==W.mark(())
assert not compact_verify_width1(on,cp,True)
# Actual ST core explicit layers need not have identical factor rows: permute
# rank term labels differently in each digit; local sums still equal T.
R=A.ST.compile_system([('const',0,0,None)]);d=R.dim;fs=P.unpack(R.witness({0:0},A.mul2),d);k=len(fs)
j=9;layers=[list(fs) for _ in range(j)]
for i,row in enumerate(layers):layers[i]=row[i%k:]+row[:i%k]
tr=[]
for h in range(3):
    tr.append(Train((1,)*(j+1),1,1,[scalar_train(row,h,1).layers[0]for row in layers]))
assert all(P.check(R.T,d,width1_terms(tr,d,k,r),A.mul2)for r in range(j))
assert full_mismatch(bytes(R.T),d,k,j,tr) is None
# Corrupt one nonzero actual term factor bit; search finds a residual output.
old=tr[0].layers[4].copy()
old[0,0]=(1-old[0,0][0],)
tr[0].layers[4]=old
# This specific bit could belong to a zero factor pair; use actual term 0
# with nonzero paired vectors so any one first-coordinate flip is detected.
assert not P.check(R.T,d,width1_terms(tr,d,k,4),A.mul2)
assert full_mismatch(bytes(R.T),d,k,j,tr) is not None
print('actual native width-one compact SAT Val roundtrip, growing guard reject',2,1)
print('actual ST individually permuted layer CPs',j,'corrupt layer mismatch',1)
