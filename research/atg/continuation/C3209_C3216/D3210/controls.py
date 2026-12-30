from spectrum3210 import *
from itertools import product
from random import Random
sys.path.insert(0,str(base/'C3193_C3200/D3194'))
import pencil as X
sys.path.insert(0,str(base/'C3169_C3176/D3170'))
import pad_transport as P
fields={1:0b11,2:0b111,3:0b1011,4:0b10011,5:0b100101,6:0b1000011}
assert all(irreducible(f)for f in fields.values())
# independent small trial factors agrees with polynomial gcd guard
for f in range(3,256,2):assert irreducible(f)==Prior.irreducible_small(f)
fixtures=[((7,11),[]),((7,11),[[(0,True)],[(0,False)]]),((11,19),[[]]),((11,19),[[(0,True)]])]
count=0;rootsN=0;rankN=0;cp=0;paid=0;mask=0
for fs,F in fixtures:
 raw=N.encode_formula(F);F0,D,gh=build(raw,fs)
 ds=[f.bit_length()-1 for f in fs]
 R=ST.compile_system(D.eqs);m=R.dim[0]//3;k=R.k;c=k-R.dim[0]
 C=len(F0);L=sum(map(len,F0));Pcnt=sum(x>0 for cl in F0 for x in cl);n=D.n
 g=gh+Pcnt+L+2*C+4*n;e=2+g+C+n;a=2+3*g+C+n;b=g+1+n+int(C+n>0)
 assert gh>=3 and len(D.eqs)==e and m==e+a and len(R.matrices)==4*a+b and R.dim[2]>R.dim[0] and c>=2*m
 sat=any(N.raw_verify(raw,w)for w in product((0,1),repeat=n))
 hs=Q.checked(D,R);S=X.actual_slices(R);piv=[i for i in range(R.dim[0])if i%3!=2];pm=sum(1<<j for j in piv)
 for h,T in enumerate(S):
    assert all(T[i]&pm==((1<<i)if h==R.dim[2]-1 else 0)for i in piv)
 A=X.combo(S,[int(i in hs)for i in range(R.dim[2])]);Ai=X.inverse(A);assert Ai is not None
 B=X.combo(S,[int(i%2)for i in range(R.dim[2])]);assert X.forbenius(Ai,B)<=2*m
 mask+=1
 word=supplied(R,D,fs[0]);assert check_wire(R,word,fs[0]) and not check_wire(R,word[:-1],fs[0]);paid+=1
 pattern=[]
 for e0,f in fields.items():
    q=1<<e0;mul=mulfield(f);roots=tuple(t for t in range(q)if heval(fs,t,mul)==0)
    wantHit=any(e0%d==0 for d in ds);assert bool(roots)==wantHit;rootsN+=q
    good=None
    # actual source assignment exhaustive n<=1
    for w,t in product(product(range(q),repeat=n),range(q)):
        s,ok=Q.evaluate(D,w,t,mul)
        want=t in roots or (all(x in (0,1)for x in w)and N.raw_verify(raw,w))
        assert ok==want;count+=1
        if ok and good is None:good=s
    assert (good is not None)==(sat or wantHit)
    rankN+=1;pattern.append(int(good is not None))
    if good is not None:
        if roots:
            t=roots[0];good,ok=Q.evaluate(D,[t]*n,t,mul);assert ok
        W=R.witness(good,mul);assert R.check_witness(W,mul);cp+=1
 # Actual square equalization and known A + chosen extension witness.
 d0=fs[0].bit_length()-1;mul=mulfield(fs[0])
 w=[sum(word[i+j]<<j for j in range(d0))for i in range(0,len(word)-1,d0)]
 terms=P.unpack(w,R.dim);shape,core,axis=P.eq_core(R.dim[0],R.dim[2]);Z=P.pad(R.T,R.dim,terms,shape,core,axis)
 Zhs=hs+[R.dim[2]]
 Zmat=X.row_mask(Q.mat(Z.T,Z.d,Zhs),Z.d[0]);assert Zmat==X.block_scalar(A,[1]*shape[0]) and X.inverse(Zmat) is not None
 assert P.check(Z.T,Z.d,Z.terms,mul) and len(Z.terms)-Z.d[0]==c
 print('actual spectrum',ds,'raw',len(raw),'SAT',sat,'e1..6',pattern,'shape',R.dim,'threshold',k,'defect',c,'square side',Z.d[0],'chosen field degree',d0,flush=True)
# Upward-union arithmetic (includes incomparable and redundant generators)
rng=Random(3210);up=0
for _ in range(500):
 ds=[rng.randrange(2,20)for j in range(rng.randrange(1,5))];e=rng.randrange(1,100);r=rng.randrange(1,10)
 assert not any(e%d==0 for d in ds) or any((e*r)%d==0 for d in ds);up+=1
print('actual source tests',count,'field element root tests',rootsN,'rank threshold cases',rankN,'actual CP',cp,'paid chosen extension word',paid,'known A',mask,'small irreducibility',127,'upward arithmetic',up,flush=True)
