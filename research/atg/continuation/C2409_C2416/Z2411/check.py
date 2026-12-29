from repair import *
from itertools import product,combinations
Fs=[(((0,1),),),(((0,1),),((0,0),)),(),(((1,0),),)]
widths=[1,1,0,2];masks=0;valid=0;proj=0;maxk=-1
# Exhaust all candidate row witnesses, all masks, all ordered distinct choices.
for flat in product((0,1),repeat=sum(widths)):
    ws=(flat[:1],flat[1:2],(),flat[2:])
    for mask in product((0,1),repeat=4):
        correct=all(not mask[i] or Q.val(Q.mark(N.encode_formula(F)),Q.mark(ws[i])) for i,F in enumerate(Fs))
        for k in range(5):
            for chosen in combinations(range(4),k):
                G,a=pack(Fs,k,mask,ws,chosen)
                expected=correct and all(mask[i] for i in chosen)
                assert Q.val(G,a)==expected;masks+=1
                if expected:
                    assert project(Fs,k,a)==(mask,ws)
                    proj+=1;maxk=max(maxk,k)
assert maxk==3
G,a=pack(Fs,2,(1,0,1,1),((1,),(0,),(),(0,0)),(0,0))
assert not Q.val(G,a)
print('actual threshold pack checks',masks,'valid projections',proj,'max core threshold',maxk,'duplicate selector rejected',flush=True)
# One actual fixed code, same degree chosen before every fixture.
E,ep=compile_delay();bits=0
for k in range(6):
    z,T=run_delay(E,ep,k,12);bits+=len(z)
    print('actual fixed code delayed',k,'steps',T,'full Q bits',len(z),flush=True)
for k in range(6,11):
    assert run_delay(E,ep,k,12,False)==delay(k)
print('actual code bits',len(E),'six full Q bits',bits,'five additional exact actual elapsed controls')
