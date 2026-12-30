# Regressions: partial assignments to signal supports compile a common gate dictionary.
from itertools import product
from random import Random
r=Random(1423); checks=0
for case in range(80):
    nx=3; ny=3; gates=[('x',i) for i in range(nx)]+[('y',i) for i in range(ny)]
    for j in range(10):
        a,b=r.randrange(len(gates)),r.randrange(len(gates)); gates.append((r.choice(('and','or','xor')),a,b))
    sup=[]
    for gate in gates:
        if gate[0]=='x': sup.append(())
        elif gate[0]=='y': sup.append((gate[1],))
        else: sup.append(tuple(sorted(set(sup[gate[1]])|set(sup[gate[2]]))))
    def op(t,a,b): return a&b if t=='and' else a|b if t=='or' else a^b
    for x in product((0,1),repeat=nx):
        V={}
        for i,gate in enumerate(gates):
            for a in product((0,1),repeat=len(sup[i])):
                m=dict(zip(sup[i],a)); t=gate[0]
                V[i,a]=x[gate[1]] if t=='x' else m[gate[1]] if t=='y' else op(t,*[V[j,tuple(m[k] for k in sup[j])] for j in gate[1:]])
        for y in product((0,1),repeat=ny):
            W=[]
            for i,gate in enumerate(gates):
                t=gate[0]; W.append(x[gate[1]] if t=='x' else y[gate[1]] if t=='y' else op(t,W[gate[1]],W[gate[2]]))
                assert W[-1]==V[i,tuple(y[k] for k in sup[i])]; checks+=1
# Local modus ponens via gate equation and true premises; bounded-arity exact indicator identity.
for p in [2,3,5]:
    for x in product((0,1),repeat=3):
        a,b,c=x; C=lambda v: ((v[2]-(1-v[0]+v[0]*v[1]))%p,(1-v[0])%p,(1-v[2])%p)
        T=lambda v: (1-v[1])%p
        ans=0
        for y in product((0,1),repeat=3):
            if T(y)==0: continue
            i=next(i for i,z in enumerate(C(y)) if z)
            delta=int(x==y); ans=(ans+T(y)*pow(C(y)[i],-1,p)*delta*C(x)[i])%p
        assert ans==T(x); checks+=1
print(f'{checks} specialization/PC local identity checks')
