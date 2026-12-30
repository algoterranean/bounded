"""Actual two-ended trellis + middle affine conditional sampler."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'C2241_C2248/D2242'))
from trellis import Q,C,basis,in_span,normalized,dotcols
# Reuse exact Gaussian routine (only definitions, no control code).
p=ROOT/'C2241_C2248/L2246/check.py'
ns={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2246)')[0],ns)
system,par=ns['system'],ns['par']

def coord_setup(F,cols,b,order):
    m,original=normalized(F)
    assert len(cols)==m and sorted(order)==list(range(m))
    ix={v:i for i,v in enumerate(order)}
    cs=tuple(tuple(sorted((ix[v],a) for v,a in c)) for c in original)
    L=tuple(cols[v] for v in order)
    S=[basis(L[t:]) for t in range(m+1)]
    r=len(basis(L))
    J=[len(basis(L[:t]))+len(S[t])-r for t in range(m+1)]
    if () in cs or not in_span(S[0],b):return None
    K=[len({tuple((i,a) for i,a in c if i>=t) for c in cs
            if c[0][0]<t<=c[-1][0]}) for t in range(m+1)]
    starts={t:[] for t in range(m)}
    for c in cs:starts[c[0][0]].append(c)
    return L,cs,S,J,K,starts

def state_layers(F,cols,b,order,cap):
    """One representative per exact residual state, up to first paid violation."""
    data=coord_setup(F,cols,b,order)
    if data is None:return {}
    L,cs,S,J,K,starts=data
    states={(0,frozenset()):()};layers={0:states}
    for t,col in enumerate(L):
        if J[t+1]+K[t+1]>cap:break
        nxt={}
        for (y,active),path in states.items():
            for v in (0,1):
                yy=y^(col if v else 0)
                if not in_span(S[t+1],b^yy):continue
                ob=set();ok=True
                for c in tuple(active)+tuple(starts[t]):
                    if (t,v) in c:continue
                    d=tuple((i,a) for i,a in c if i!=t)
                    if not d:ok=False;break
                    ob.add(d)
                if ok:nxt.setdefault((yy,frozenset(ob)),path+(v,))
        assert len(nxt)<=2**(J[t+1]+K[t+1])
        states=nxt;layers[t+1]=states
        if not states:break
    return layers

def statesig(F,cols,b,order,path):
    data=coord_setup(F,cols,b,order)
    if data is None:return None
    L,cs,S,J,K,starts=data;t=len(path)
    y=dotcols(L[:t],path)
    if not in_span(S[t],b^y):return None
    ob=set()
    for c in cs:
        if c[0][0]>=t:continue
        if any(i<t and path[i]==a for i,a in c):continue
        d=tuple((i,a) for i,a in c if i>=t)
        if not d:return None
        ob.add(d)
    return y,frozenset(ob)

def middle(F,cols,b,s,order,a,e,pre,rev):
    """Residual exact middle equations and raw clauses after chosen outside reps."""
    m,cs=normalized(F)
    assert 0<=a<=e<=m and len(pre)==a and len(rev)==m-e
    fixed=dict(zip(order[:a],pre))
    fixed.update(zip(order[e:][::-1],rev))
    mids=order[a:e];ix={v:i for i,v in enumerate(mids)}
    b0=b
    for i,v in fixed.items():
        if v:b0^=cols[i]
    eq=[(sum(((cols[v]>>j)&1)<<k for k,v in enumerate(mids)),(b0>>j)&1) for j in range(s)]
    sol=system(len(mids),eq)
    if sol is None:return None
    residual=[]
    for c in cs:
        if any(i in fixed and fixed[i]==v for i,v in c):continue
        d=tuple((ix[i],v) for i,v in c if i not in fixed)
        if not d:return None
        # Exact jointly-entailing clause drop (L2246).
        if system(len(mids),eq+[(1<<i,1-v) for i,v in d]) is None:continue
        residual.append(d)
    return fixed,mids,sol,eq,tuple(residual)

def restore(m,mid,z):
    fixed,mids,sol,eq,res=mid
    u0,K,r=sol
    assert len(z)>=len(K)
    w=u0
    for b,k in zip(z,K):
        if b:w^=k
    if not all(any((w>>i&1)==v for i,v in c) for c in res):return None
    u=[0]*m
    for i,v in fixed.items():u[i]=v
    for k,i in enumerate(mids):u[i]=(w>>k)&1
    return tuple(u)

def decode(F,cols,b,s,order,tape,cap=None):
    """One public tape; evaluate all paid cut/state pairs. No hidden plan."""
    parsed=normalized(F)
    if parsed is None:return None,{}
    m,_=parsed
    if (len(cols)!=m or len(tape)<m or sorted(order)!=list(range(m)) or
        s<0 or b<0 or b.bit_length()>s or any(x<0 or x.bit_length()>s for x in cols)):
        return None,{}
    N=max(1,len(F)+m*(s+1)+s)
    paid=2*((N+2).bit_length()-1)
    cap=paid if cap is None else min(cap,paid)
    forward=state_layers(F,cols,b,order,cap)
    backward=state_layers(F,cols,b,order[::-1],cap)
    count=0
    for a,ps in sorted(forward.items(),reverse=True):
        for d,rs in sorted(backward.items(),reverse=True):
            e=m-d
            if a>e:continue
            for pre in ps.values():
                for rev in rs.values():
                    count+=1
                    M=middle(F,cols,b,s,order,a,e,pre,rev)
                    if M is None:continue
                    v=restore(m,M,tape)
                    if v is not None:
                        w=bytes(Q.mark(v))
                        assert Q.val(F,w) and dotcols(cols,v)==b
                        return w,{'a':a,'e':e,'pairs':count,'forward_cuts':len(forward),'backward_cuts':len(backward)}
    return None,{'pairs':count,'forward_cuts':len(forward),'backward_cuts':len(backward)}
