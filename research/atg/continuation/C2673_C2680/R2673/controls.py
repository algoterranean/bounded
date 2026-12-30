"""Finite controls for literal first-earlier-reference/otherwise-local-source semantics.
No claim that Python replaces the arbitrary-model Lean proof."""
import random

rng = random.Random(2665)
def run(tags, L, R, X, Y, cap):
    h=len(tags)
    # Internal numeric bank rows are read at width cap. Use lengths of
    # arbitrary actual bitstrings, not necessarily all-one source markers.
    x=[len(z[:cap].rstrip("0")) for z in X]
    y=[len(z[:cap].rstrip("0")) for z in Y]
    a=[]; b=[]; f=[]; paid=[]
    def read(w, bank, trace, i):
        js=[j for j in w[i] if j<i]
        return trace[min(js)] if js else bank[i]
    for i,d in enumerate(tags):
        aa,ab=read(L,x,a,i),read(R,y,a,i)
        fa,fb=read(L,x,f,i),read(R,y,f,i)
        ba,bb=read(L,list(map(bool,x)),b,i),read(R,list(map(bool,y)),b,i)
        value=aa*ab if d else aa+ab
        fv=fa*fb if d else fa+fb
        a.append(min(cap,value)); f.append(fv)
        b.append(ba and bb if d else ba or bb)
        paid.append(value<=cap)
        assert bool(a[-1])==b[-1] == bool(f[-1])
        if all(paid): assert a[-1]==f[-1]
    o1=read(L,x,a,h)
    o2=read(L,list(map(bool,x)),b,h)
    o3=read(L,x,f,h)
    assert bool(o1)==o2==bool(o3)
    return len(a),sum(paid),sum(not p for p in paid),all(paid)
tot=0; p=0; c=0; full=0
for fixture in range(256):
    h=rng.randrange(0,20)
    cap=rng.randrange(1,24)
    tags=[bool(rng.getrandbits(1)) for _ in range(h)]
    # Include malformed forward references (ignored), duplicate and simultaneous
    # earlier pointers; the archived Wire.index chooses the first earlier.
    L=[[rng.randrange(h+3) for _ in range(rng.randrange(5))] for _ in range(h+1)]
    R=[[rng.randrange(h+3) for _ in range(rng.randrange(5))] for _ in range(h)]
    X=["".join(str(rng.randrange(2)) for _ in range(rng.randrange(cap+5))) for _ in range(h+1)]
    Y=["".join(str(rng.randrange(2)) for _ in range(rng.randrange(cap+5))) for _ in range(h)]
    a,b,d,e=run(tags,L,R,X,Y,cap); tot+=a; p+=b; c+=d; full+=e
# Literal repeated squaring causes runaway magnitude but support still matches.
a,b,d,e=run([True]*12,[[]]+[[i-1] for i in range(1,13)],
            [[]]+[[i-1] for i in range(1,12)],["11"]+[""]*12,["11"]+[""]*11,3)
tot+=a;p+=b;c+=d;full+=e
print("257 shared wired DAGs",tot,"literal rows,",p,"locally paid,",c,"clipped,",full,"globally paid; support/full/capped agrees.")
