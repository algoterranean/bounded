"""Paid actual raw-witness repair via syndrome trellis + residual clause sets."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'C2209_C2216/Z2211'))
import closure as C
Q=C.Q
def basis(cols):
    b={}
    for x in cols:
        while x:
            i=x.bit_length()-1
            if i not in b:
                b[i]=x;break
            x^=b[i]
    return b
def in_span(b,x):
    while x:
        i=x.bit_length()-1
        if i not in b:return False
        x^=b[i]
    return True
def dotcols(cols,u):
    y=0
    for c,z in zip(cols,u):
        if z:y^=c
    return y
def normalized(F):
    cs=C.parsed(F)
    if cs is None:return None
    m=C.width(F)
    # Actual width remains paid by all raw literals, including tautologies.
    cs=tuple(sorted(set(tuple(sorted(set(c))) for c in cs if not any((i,1-b) in c for i,b in c))))
    return m,cs
def repair(F,cols,b,s,h,order=None):
    """Public exact equations L*u=b, at most h combined state bits.
    cols are r-bit integer column masks, explicitly paid; r=s.
    Return ('yes',marked witness,stats), ('no',None,stats), or ('unknown',None,stats).
    No hypothetical W or private plan used by decoder.
    """
    n=normalized(F)
    if n is None or s<0 or h<0 or b<0 or b.bit_length()>s:
        return 'malformed',None,{}
    m,cs=n
    if len(cols)!=m or any(x<0 or x.bit_length()>s for x in cols):
        return 'malformed',None,{}
    if () in cs:return 'no',None,{}
    order=tuple(range(m)) if order is None else tuple(order)
    if sorted(order)!=list(range(m)):return 'malformed',None,{}
    ix={v:i for i,v in enumerate(order)}
    cols=tuple(cols[v] for v in order)
    cs=tuple(tuple(sorted((ix[v],a) for v,a in c)) for c in cs)
    full=basis(cols);r=len(full)
    if not in_span(full,b):return 'no',None,{}
    S=[basis(cols[t:]) for t in range(m+1)]
    J=[len(basis(cols[:t]))+len(S[t])-r for t in range(m+1)]
    # k_t counts DISTINCT suffix clause shapes spanning t (seen <t).
    K=[len({tuple((i,a) for i,a in c if i>=t) for c in cs
          if c[0][0]<t<=c[-1][0]}) for t in range(m+1)]
    budget=max((j+k for j,k in zip(J,K)),default=0)
    stats={'m':m,'equation_rank':r,'kernel':m-r,'max_j':max(J,default=0),
           'max_k':max(K,default=0),'budget':budget,'states':1}
    if budget>h:return 'unknown',None,stats
    starts={t:[] for t in range(m)}
    for c in cs:starts[c[0][0]].append(c)
    # Backpointer representative prefix; conceptually store backpointer to
    # earlier state. Using full prefix here only adds polynomial overhead.
    states={(0,frozenset()):()}
    for t,col in enumerate(cols):
        nxt={}
        for (y,active),path in states.items():
            for v in (0,1):
                yy=y^(col if v else 0)
                if not in_span(S[t+1],b^yy):continue
                obligations=set();ok=True
                for c in tuple(active)+tuple(starts[t]):
                    assert c and c[0][0]>=t
                    if (t,v) in c:continue
                    d=tuple((i,a) for i,a in c if i!=t)
                    if not d:ok=False;break
                    obligations.add(d)
                if ok:nxt.setdefault((yy,frozenset(obligations)),path+(v,))
        states=nxt
        assert len(states)<=2**(J[t+1]+K[t+1])
        stats['states']=max(stats['states'],len(states))
        if not states:return 'no',None,stats
    p=states.get((b,frozenset()))
    if p is None:return 'no',None,stats
    u=[0]*m
    for i,v in zip(order,p):u[i]=v
    w=bytes(Q.mark(u))
    assert Q.val(F,w)
    return 'yes',w,stats

def paid_repair(F,cols,b,s,order=None):
    """Example fixed uniform cost exponent, not a caller-chosen binary cap."""
    paid=len(F)+sum(max(1,x.bit_length()) for x in cols)+max(1,b.bit_length())+max(1,s.bit_length())
    h=2*((paid+2).bit_length()-1)
    return repair(F,cols,b,s,h,order)
