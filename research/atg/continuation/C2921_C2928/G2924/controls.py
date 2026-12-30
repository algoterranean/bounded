"""Key-indexed affine witness orbit, actual native packet and raw verification."""
from pathlib import Path
import sys,itertools,collections
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
code=N.serialize((N.Row(1,(0,)*5+(1,)*6),)*972,1,5)
parsed=N.parse(code,5)
def packet(f,w):
    q,tab=parsed
    M=N.Machine(f,5,q,lambda s,a,w:tab[N.scan_index(s,a,w)])
    hist=[Q.snap(M)];M.step();hist.append(Q.snap(M))
    rec=Q.build(code,f,hist,1,w)
    assert Q.check_q(code,Q.mark(f),Q.mark([1]),Q.mark(()),rec,parsed)
    return rec
def raw(cs):return N.encode_formula(cs)
def parse(F):
    assert len(F)%3==0
    ts=[4*F[i]+2*F[i+1]+F[i+2] for i in range(0,len(F),3)]
    out=[];i=0
    while i<len(ts):
        assert ts[i]==0;i+=1;row=[]
        while ts[i]!=1:
            assert ts[i] in (2,3);b=ts[i]==2;i+=1
            start=i
            while ts[i]==4:i+=1
            assert i>start and ts[i]==5
            row.append((i-start-1,b));i+=1
        i+=1;out.append(tuple(row))
    return tuple(out)
def obs(groups,s):return tuple(sum(s[i] for i in g)%2 for g in groups)
def formula(groups,a,h):
    c=[]
    for g,k in zip(groups,a):
        for bits in itertools.product((0,1),repeat=len(g)):
            if sum(bits)%2!=k:c.append(tuple((i,not b) for i,b in zip(g,bits)))
    c.extend(((i,True),(i,False)) for i in range(h))
    return raw(c)
def syndrome(groups,F,h):
    # source-known raw key grammar; exact re-encoding avoids malformed keys.
    rows=parse(F);a=[];offset=0
    for g in groups:
        row=rows[offset]
        assert tuple(i for i,b in row)==g
        a.append(1-(sum(not b for i,b in row)%2))
        offset+=2**(len(g)-1)
    assert F==formula(groups,a,h)
    return tuple(a)
def solve(h,groups,a):
    # Canonical solution by fixed Gaussian pivot order, free variables zero.
    M=[[int(i in g) for i in range(h)]+[b] for g,b in zip(groups,a)]
    piv=[];r=0
    for j in range(h):
        p=next((k for k in range(r,len(M)) if M[k][j]),None)
        if p is None:continue
        M[r],M[p]=M[p],M[r]
        for k in range(len(M)):
            if k!=r and M[k][j]:M[k]=[x^y for x,y in zip(M[k],M[r])]
        piv.append(j);r+=1
    assert all(not row[-1] for row in M[r:])
    s=[0]*h
    for k,j in enumerate(piv):s[j]=M[k][-1]
    assert obs(groups,s)==tuple(a)
    return tuple(s),r
for h,groups in [(3,[(0,1,2)]),(6,[(0,2,4),(1,3,5)]),(7,[(0,2,5),(1,2,6),(0,3,4),(3,5,6)])]:
    G=raw(tuple(((i,True),(i,False)) for i in range(h)))
    counts=collections.Counter();menu={};prior=target=canonical=0
    for s in itertools.product((0,1),repeat=h):
        p=packet(G,s);prior+=1
        t=tuple(Q.unmark(p.assignment));assert t==s
        F=formula(groups,obs(groups,t),h)
        assert N.raw_verify(F,t)
        packet(F,t);target+=1
        z,r=solve(h,groups,syndrome(groups,F,h))
        if F not in menu:
            assert N.raw_verify(F,z);packet(F,z);canonical+=1
            menu[F]=z
        assert menu[F]==z
        counts[F]+=1
        # Rebuild actual old packet on canonical seed; same formula/code/first terminal.
        p2=packet(G,z);prior+=1
        assert p.t==p2.t and p.trace==p2.trace and p.clock==p2.clock
        assert F==formula(groups,obs(groups,tuple(Q.unmark(p2.assignment))),h)
    assert len(counts)==2**r and set(counts.values())=={2**(h-r)}
    print('seed width',h,'row rank',r,'actual raw keys',len(counts),
          'identity support rank per key',2**(h-r),'candidate roster per key',1,
          'genuine old packets',prior,'actual target packets',target,
          'canonical candidate packets',canonical)
    if h==6:
        F=next(iter(menu))
        bad=F[:-3]
        try:syndrome(groups,bad,h)
        except (AssertionError,IndexError):pass
        else:raise AssertionError('malformed key accepted')
print('malformed raw key rejected; source-aware canonical seed selected before future repeated witness')
