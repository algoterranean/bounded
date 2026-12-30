"""Actual raw/Q sufficient summary with hidden selected free-padding tail.
All legal labels lift from every concrete history in same summary fiber."""
from pathlib import Path
from itertools import product
base=Path(__file__).resolve().parents[2]
src=(base/'C3129_C3136/A3134/controls.py').read_text()
exec(compile(src[:src.index('qs=badqs=rawchecks')],'stages3134','exec'),globals())

def taut(s):
    assert s>0
    return N.encode_formula([[(s-1,True),(s-1,False)]])
def parity(tail):return sum(tail)%2
def summarize(n,s,z):
    a=Q.unmark(z.assignment) if z.yes else None
    if a is None or len(a)!=n+s:return None
    x=interpret(n,Q.mark(a[:n]),True)
    if x is None:return None
    return x.bit_length()-1,parity(a[n:])
def rep_body(n,s,S):
    i,p=S
    return bits(1<<i,n)+[p]+[0]*(s-1)
def make_second(n,S,tail):
    i,p=S
    core=N.encode_formula(decode(onehot(n))+[[(i,False)]]+
        [[(j,False)] for j in range(n) if j%2!=p])
    # Raw varying legal alias padding depends on full hidden actual tail,
    # including weight (not factored through summary), but core unchanged.
    extra=1+sum(tail)
    return graft(core,taut(extra)),extra

m=1;n=4;s=3
first=graft(onehot(n),taut(s));E=code(1,True);p=N.parse(E,5)
summaries={(i,b) for i in range(n) for b in (0,1)}
abstract={(i,b,j) for i,b in summaries for j in range(n) if j!=i and j%2==b}
outputs={( (1<<i)|(1<<j),b) for i,b,j in abstract}
qs=badqs=repchecks=actual_edges=0;raw_lengths={S:set() for S in summaries};seen={S:set() for S in summaries}
z0=packet(E,p,first,m,rep_body(n,s,(0,0)),True)
D=descriptor(m,z0)
for i in range(n):
    for tail in product(range(2),repeat=s):
        a=bits(1<<i,n)+list(tail)
        z=packet(E,p,first,m,a,True)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*m),Q.mark([]),z,p);qs+=1
        S=summarize(n,s,z);assert S==(i,parity(tail))
        rep=rep_body(n,s,S);zr=packet(E,p,first,m,rep,True)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*m),Q.mark([]),zr,p)
        assert summarize(n,s,zr)==S;repchecks+=1
        F2,extra=make_second(n,S,tail);raw_lengths[S].add(len(F2))
        legal=set()
        for j in range(n):
            a2=bits(1<<j,n)+[0]*extra
            z2=packet(E,p,F2,m,a2,True)
            rv=Q.check_q(E,Q.mark(F2),Q.mark([1]*m),Q.mark([]),z2,p)
            assert rv==((i,S[1],j) in abstract)
            if not rv:badqs+=1;continue
            qs+=1;actual_edges+=1;legal.add(j)
            proj=Q.unmark(z2.assignment)[:n];assert tuple(proj)==tuple(bits(1<<j,n))
            out=((1<<i)|(1<<j),S[1]);assert out in outputs
            # Every concrete h in fiber has all these actual selected lifts.
        assert legal=={j for ii,b,j in abstract if (ii,b)==S}
        seen[S]|=legal
assert all(len(v)>1 for v in raw_lengths.values())
# Same partial summary i=0, different retained parity: j=2 enabled vs disabled.
even,_=make_second(n,(0,0),(0,0,0));odd,_=make_second(n,(0,1),(1,0,0))
assert N.raw_verify(even,bits(1<<2,n)+[0])
assert not N.raw_verify(odd,bits(1<<2,n)+[0,0])
# Fixed later raw generator with actual compressed residual block.
# Fallback image only the exact quotient outputs (twohot and flag).
positive=N.encode_formula([[(0,True)],[(2,True)],[(n,False)]])
negative=N.encode_formula([[(0,True)],[(1,True)],[(2,True)],[(n,True),(n,False)]])
menutests=val=0;maxraw=0
for i,C in enumerate((positive,negative)):
    B,G,W,ok=block(m,D,C);F=graft(B,C);maxraw=max(maxraw,len(F))
    words=[G+bits(mask,n)+[b] for mask,b in sorted(outputs)]
    flags=[N.raw_verify(F,w) for w in words];menutests+=len(flags)
    assert any(flags)==(i==0)
    known=[1]*n+[0]
    assert N.raw_verify(F,G+known);assert N.raw_verify(F,W+known)==ok;val+=2
    z3=packet(E,p,F,m,G+known,True)
    assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(words[0]),z3,p);qs+=1
print('actual first histories',n*2**s,'summary states',len(summaries),'abstract continuation edges',len(abstract),
      'actual every-fiber lifts',actual_edges,'quotient outputs',len(outputs),
      'actual Q pass',qs,'actual invalid Q',badqs,'representative Q',repchecks,
      'distinct physical raw lengths per fiber',sorted(len(v) for v in raw_lengths.values()),
      'actual menu Val',menutests,'raw Val',val,'max wrapped raw',maxraw,'omit-parity reject confirmed')
