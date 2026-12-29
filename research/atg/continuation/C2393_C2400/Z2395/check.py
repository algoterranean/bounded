from cook import *
from itertools import product
import random
rng=random.Random(2395)
# Exhaust all assignments including auxiliary bits for small circuits to test
# converse on arbitrary satisfying SAT witnesses, not just lifted candidates.
gates=0;allassign=0;projected=0;reflect=0
for n in range(1,4):
    for rep in range(12):
        C=Circuit(n)
        for i in range(3):
            op=rng.choice(('0','1','NOT','AND','OR','XOR'))
            C.add(op,*(rng.randrange(C.n+len(C.g)) for _ in range({'0':0,'1':0,'NOT':1,'AND':2,'OR':2,'XOR':2}[op])))
        o=rng.randrange(C.n+len(C.g));F=C.raw(o)
        clauses=C.cnf(o);gates+=len(C.g)
        for a in product((0,1),repeat=n+len(C.g)):
            w=a[:n];expected=C.evaluate(w)
            valid=Q.val(F,Q.mark(a))
            assert valid==(a==expected and bool(expected[o]))
            if valid:assert C.backward(o,Q.mark(a))==w;projected+=1
            allassign+=1
        for w in product((0,1),repeat=n):
            f=C.forward(o,w);assert Q.val(F,f)==bool(C.evaluate(w)[o]);reflect+=1
        # Wrong width never validates; highest-name anchor pays unused coordinates.
        assert not Q.val(F,Q.mark((0,)*(n+len(C.g)+1)))
print('circuit arbitrary actual raw Val',allassign,'projections',projected,'forward reflections',reflect,'gates',gates)
# Natural subset sum source, exact nonnegative bounded arithmetic addition.
cases=[((),0),((),1),((0,),0),((1,2,3),3),((5,9),1),((2,3,7),10)]
for _ in range(20):
    w=tuple(rng.randrange(0,16) for _ in range(rng.randrange(0,5)))
    cases.append((w,rng.randrange(0,32)))
sassign=sproj=rawbits=0;maxgate=0
for weights,target in cases:
    C,o,B=subset(weights,target);F=C.raw(o);rawbits+=len(Q.unmark(F));maxgate=max(maxgate,len(C.g))
    for w in product((0,1),repeat=len(weights)):
        expected=sum(x*b for x,b in zip(weights,w))==target
        a=C.forward(o,w);assert Q.val(F,a)==expected
        if expected:assert C.backward(o,a)==w;sproj+=1
        sassign+=1
print('subset sum cases',len(cases),'source assignments',sassign,'genuine SAT projections',sproj,'raw bits',rawbits,'max gates',maxgate)
# Actual historical Q on small compiled circuit SAT formula using literal Val portfolio.
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio
C=Circuit(1);o=C.add('NOT',0);F=C.raw(o);w=(0,);a=C.evaluate(w)
E,ep,u=compile_portfolio((a,));z,hit,T=run_portfolio(E,ep,u,(a,),F)
assert hit==a and Q.qcheck(E,u,F,Q.mark(a),z,ep) and C.backward(o,Q.mark(a))==w
print('actual compiled circuit positive Q',len(z),'bits','steps',T,'raw length',len(Q.unmark(F)))
Cneg=Circuit(1);on=Cneg.add('0');Fn=Cneg.raw(on)
zn,hitn,Tn=run_portfolio(E,ep,u,(a,),Fn)
assert hitn is None and Q.qcheck(E,u,Fn,bytearray(),zn,ep)
for w in ((0,),(1,)):
    assert not Q.val(Fn,Cneg.forward(on,w)) and Q.qcheck(E,u,Fn,Cneg.forward(on,w),zn,ep)
print('same actual native code negative circuit Q',len(zn),'bits','steps',Tn,'raw length',len(Q.unmark(Fn)))
