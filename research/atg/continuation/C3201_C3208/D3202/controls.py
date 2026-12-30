from parity3202 import *
from itertools import product
import sys
sys.path.insert(0,str(base/'C3169_C3176/D3170'))
import pad_transport as P
sys.path.insert(0,str(base/'C3193_C3200/D3194'))
import pencil as X
field={2:0b11,4:0b111,8:0b1011,16:0b10011}
mul={q:mulfield(f)for q,f in field.items()}
assert all(irreducible_small(f)for f in field.values())
assert not roots(mul[2],2) and not roots(mul[8],8)
assert roots(mul[4],4)==(2,3) and len(roots(mul[16],16))==2
fixtures=[[],[[]],[[(0,True)]],[[(0,True)],[(0,False)]],[[(0,True),(1,False)],[(1,True)]]]
total=0;gf8=0;gf16=0;gf4=0;pad=0;anti=0
for F in fixtures:
 raw=N.encode_formula(F);F0,D=build(raw);R=ST.compile_system(D.eqs);d=R.dim;m=d[0]//3;k=R.k;c=k-d[0]
 C=len(F0);L=sum(map(len,F0));Pcount=sum(x>0 for cl in F0 for x in cl);n=D.n
 e=5+Pcount+L+3*C+5*n;a=11+3*Pcount+3*L+7*C+13*n;b=4+int(C+n>0)+Pcount+L+2*C+5*n
 assert len(D.eqs)==e and m==e+a and len(R.matrices)==4*a+b
 assert len(R.matrices)-3*m==Pcount+L+3*n+int(C+n>0) and d[2]>d[0] and c>=2*m
 anti_mask=Q.checked(D,R);anti+=len(R.normalized)
 # Every field's concrete assignments: exact expected iff root or
 # all source coordinates Boolean and original literal Val.
 Y={}
 for q in field:
    sol=None
    for w,t in product(product(range(q),repeat=n),range(q)):
        vals,ok=Q.evaluate(D,w,t,mul[q])
        want=(t in roots(mul[q],q)) or (all(x in (0,1)for x in w) and N.raw_verify(raw,w))
        assert ok==want;total+=1
        if ok and sol is None:sol=vals
    Y[q]=sol
 assert Y[4] is not None and Y[16] is not None and ((Y[8] is None)==(Y[2] is None))
 # Actual full CP coordinates in GF4/GF8/GF16, no F2 reinterpretation
 # of a nonbinary factor. Force chosen even root and nonbinary inputs.
 for q in (4,16):
    t=roots(mul[q],q)[0];w=[t]*n;s,ok=Q.evaluate(D,w,t,mul[q]);assert ok
    fac=R.witness(s,mul[q]);assert R.check_witness(fac,mul[q])
    if q==4:gf4+=1;W4=P.unpack(fac,d);assert Q.valid4(R,Q.pack4(fac))
    else:
        gf16+=1
        # Uniform embedding GF4 -> GF16 agrees with actual evaluator.
        root=roots(mul[16],16)[0]
        emb=lambda f: (f&1)^(root if f&2 else 0)
        s4,_=Q.evaluate(D,[2]*n,2,mul[4]);W=R.witness(s4,mul[4])
        assert tuple(map(emb,W))==fac
 if Y[8] is not None:
    W8=R.witness(Y[8],mul[8]);assert R.check_witness(W8,mul[8]);gf8+=1
 # Actual all-mask structural pivot + known A check
 slices=X.actual_slices(R);piv=[i for i in range(d[0])if i%3!=2];pm=sum(1<<j for j in piv)
 for h,A in enumerate(slices):
    assert all(A[i]&pm==((1<<i)if h==d[2]-1 else 0)for i in piv)
 A=X.combo(slices,[int(h in anti_mask)for h in range(d[2])]);assert X.inverse(A) is not None
 # Preserve actual W4 and known A in rank-additive square plus one diag
 shape,core,axis=P.eq_core(d[0],d[2]);Q0=P.pad(R.T,d,W4,shape,core,axis);side=Q0.d[0]
 dd,cc,ax=P.diag_core(1);Q1=P.pad(Q0.T,Q0.d,Q0.terms,dd,cc,ax)
 hs=anti_mask+[d[2],side]
 Ma=X.row_mask(Q.mat(Q1.T,Q1.d,hs),Q1.d[0]);assert Ma==X.block_scalar(A,[1]*(shape[0]+1)) and X.inverse(Ma) is not None
 assert P.check(Q1.T,Q1.d,Q1.terms,mul[4]) and len(Q1.terms)-Q1.d[0]==c;pad+=1
 print('actual parity ST raw',len(raw),'n',n,'shape',d,'threshold',k,'defect',c,'2m',2*m,'known A mask',len(anti_mask),'GF8 rank k',Y[8] is not None,'GF16 rank k',True,'padded square',Q1.d[0],flush=True)
# Confirm parity of root criterion by exact modular integer control, not
# giant field materialization.
for e in range(1,65):assert ((2**e-1)%3==0)==(e%2==0)
print('actual all-field source assignment checks',total,'GF4 CP',gf4,'GF8 CP',gf8,'GF16 CP',gf16,'all-false normalized equations',anti,'actual square+padded W4/A',pad,'extension order arithmetic64',flush=True)
