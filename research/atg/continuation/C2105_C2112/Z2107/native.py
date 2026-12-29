"""Actual physical structural transform and original extended-resolution splice."""
from produce import *
from proof import forward,backward,actual_receipt
Psrc,q,rows=S.compile_source(('start',),S.sparse_step)
def raw(C):return tuple(tuple((abs(l)-1,int(l>0)) for l in c) for c in C)
def signed(C):return [tuple((v+1) if b else -(v+1) for v,b in c) for c in C]
def sh(l,n):return (abs(l)+n)*(1 if l>0 else -1)
def splice(Fraw,Kraw,C,PK,last):
    # Actual G2020 deterministic forward defs and exact shifted target goals.
    n=S.width(C)
    P,refs=forward(C)
    assert actual_receipt(Fraw,Kraw,P,refs,False)
    assert len(refs)==len(PK.base)
    mapped=[]
    for c,d in zip(PK.lines,PK.data):
        tag,*a=d
        target=frozenset(sh(l,n) for l in c)
        if tag=='input':z=refs[a[0]]
        elif tag=='res':
            i,j,p=a;z=resolve(P,mapped[i],mapped[j],sh(p,n))
        elif tag=='weak':
            z=weak(P,mapped[a[0]],target)
        else:raise AssertionError(tag)
        assert P.lines[z]==target
        mapped.append(z)
    r=mapped[last];assert P.checked([frozenset()],[r])
    return P,r

def run(C):
    F=N.encode_formula(raw(C));K,t=S.native(Psrc,F);K=tuple(K);D=S.rawparse(K)
    assert D==S.spec(raw(C))[0]
    z,w,P,out,stats=solve(signed(D),S.width(D),cap=4)
    truth=any(N.raw_verify(F,v) for v in product((0,1),repeat=S.width(raw(C))))
    assert z==('yes' if truth else 'no')
    if z=='no':
        O,r=splice(F,K,raw(C),P,out[0])
        assert len(O.defs)>0
        print('actual native UNSAT width',S.width(D),'steps',t,'bits',len(K),'target rows',len(P.lines),'original ER rows',len(O.lines),'exact empty',r,'stats',stats,flush=True)
        return O,r
    assert N.raw_verify(K,w)
    B,br=backward(raw(C));assert actual_receipt(F,K,B,br,True)
    assert N.raw_verify(F,S.backward(raw(C),w))
    print('actual native SAT width',S.width(D),'steps',t,'bits',len(K),'target receipt rows',len(P.lines),'backward receipt rows',len(B.lines),'stats',stats,flush=True)
    return None,None

# 3-variable all 8 forbidden tuples: no SCC or pure simplification
# after the actual source's copy and auxiliary scaffolding is removed.
C=[tuple((j+1)*(1 if not(z>>j&1) else -1) for j in range(3)) for z in range(8)]
U,r=run(C)
run(C[:-1])
# Actual small physical cycle/binary example for historical exact code replay.
V,s=run([(1,2),(-1,2),(1,-2),(-1,-2)])
