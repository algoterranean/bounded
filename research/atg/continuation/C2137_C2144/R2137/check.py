from pathlib import Path
import runpy,random
v=runpy.run_path(str(Path(__file__).resolve().parents[2]/'C2121_C2128/R2121/check.py'))
Q,N,P=v['Q'],v['N'],v['P']
physical,machine=v['physical'],v['machine']
# Independent execution of actual bounded-notation recurrence: every
# prefix of y contributes candidate length(previous prefix), cap current length.
def scan(y,test):
    z=0
    for i in range(y.bit_length()):
        z+=test(i)*(i+1)
        if z>i+1:z=0
    return z
def cert(test,m,c):
    return c.bit_length()<=m and test(c)==1
rng=random.Random(2137)
physical_checks=mutations=underpaid=0
for clauses,w in [([[(0,1)]],(1,)),([[(0,0),(1,1)]],(0,0)),([[(1,1)]],(0,1))]:
    F=N.encode_formula(clauses);Fm=Q.mark(F)
    for q in (1,2,3):
      for yes in (False,True):
        E=machine(q,yes); U=Q.mark((1,)*2)
        rec=P.build(E,F,physical(E,F),2,w if yes else None)
        z=Q.packet(rec);zn=Q.wordnum(z)
        challenge=Q.mark(w) if yes else bytearray()
        assert Q.qnum(*(Q.wordnum(i) for i in (E,U,Fm,challenge,z)))
        for m in (3,5,7):
          n=1<<m; a=rng.randrange(1,n,2);b=rng.randrange(n);c=rng.randrange(n);target=(a*c+b)%n
          def test(i):return int(0<=i<n and (a*i+b)%n==target)
          assert zn.bit_length()>=n
          assert cert(test,m,c) and scan(zn,test)==c+1
          assert [i for i in range(n) if cert(test,m,i)]==[c]
          assert not cert(test,m,n+c)
          mutations+=n
          physical_checks+=1
          if c>0:
            short=1<<(c-1)
            assert cert(test,m,c) and scan(short,test)==0
            underpaid+=1
print('actual passing physical packets used as scan budget',physical_checks,'bad certificate candidates',mutations-physical_checks,'underpaid false-equality controls',underpaid)
# Concrete one-hot bit predicate agrees with actual parity(msp(mask,index)).
for c in range(100):
    test=lambda i:int(((1<<c)>>i)&1)
    assert scan(1<<c,test)==c+1 and scan(1<<max(0,c-1),test)==(0 if c else 1)
print('one-hot bit predicate 100 cases')
# Soundness really needs global uniqueness/nonzero support, not merely
# some short accepted certificate: multi-hit scan can overflow its cap.
test=lambda i:int(i in (0,2))
assert cert(test,2,0) and cert(test,2,2)
assert scan(8,test)==0
print('multi-hit certificate counterexample',scan(8,test))
