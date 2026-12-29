"""Physically normalized actual GF2 affine-XOR shell, real structural splice."""
from affine_er import *
from produce import yes
from proof import forward,backward,actual_receipt
Psrc,q,rr=S.compile_source(('start',),S.sparse_step)
def raw(C):return tuple(tuple((abs(l)-1,int(l>0)) for l in sorted(c)) for c in C)
def sh(l,n):return lit(abs(l)+n,int(l>0))

def backward_splice(F,K,A,last):
    old=raw(A.base);P,refs=backward(old)
    assert actual_receipt(F,K,P,refs,True)
    # Existing combined namespace occupies old-source width+target width.
    occupied=max(abs(l) for c in P.base+P.defs for l in c)
    def rename(l):
        v=abs(l)
        return lit(v if v<=A.initial_width else occupied+(v-A.initial_width),int(l>0))
    def mapped(c):return frozenset(rename(l) for l in c)
    extrefs=[]
    for c in A.P.defs:
        d=mapped(c);j=len(P.defs);P.defs.append(d);extrefs.append(P.add(d,('def',j)))
    rr=[]
    for c,d in zip(A.P.lines,A.P.data):
        tag,*x=d
        if tag=='input':r=refs[x[0]]
        elif tag=='def':r=extrefs[x[0]]
        elif tag=='res':r=resolve(P,rr[x[0]],rr[x[1]],rename(x[2]))
        elif tag=='weak':r=weak(P,rr[x[0]],mapped(c))
        else:raise AssertionError(tag)
        assert P.lines[r]==mapped(c);rr.append(r)
    r=rr[last];assert not P.lines[r] and P.checked([frozenset()],[r])
    return P,r

def control():
    for sat in (False,True):
        C=[[(1,0)],[(2,0)],[(3,int(not sat))]]
        z,w,A,r,st=solve(2,C,3)
        F=N.encode_formula(raw(A.base));D,t=S.native(Psrc,F);K=tuple(D)
        assert S.rawparse(K)==S.spec(raw(A.base))[0]
        if sat:
            assert N.raw_verify(F,w)
            P,refs=forward(raw(A.base));assert actual_receipt(F,K,P,refs,False)
            assert N.raw_verify(K,S.forward(raw(A.base),w))
            print('actual affine-shell physical normalized SAT',len(K),'bits',t,'steps',S.width(S.rawparse(K)),'width; actual forward Val PASS')
        else:
            P,r=backward_splice(F,K,A,r)
            print('actual affine-shell physical normalized UNSAT',len(K),'bits',t,'steps',S.width(S.rawparse(K)),'width; checked backward ER empty',len(P.lines),'rows')
if __name__=='__main__':control()
