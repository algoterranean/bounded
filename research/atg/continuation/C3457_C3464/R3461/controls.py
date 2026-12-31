"""Actual historical first terminal/clock words and direct finite
evaluation of the intrinsic BinaryPVFormation.Code and Term constructors.
This is a Python transcription, not an arbitrary proof extraction.
"""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as P
N=P.N

def var(j): return ('var',j)
def app(c,*args): return ('app',c,args)
def compose(t):return ('compose',t)
def notation(g,h0,h1,b):return ('notation',g,h0,h1,b)
def const1():return app(('succ',),app(('zero',)))
def constant(c):
    t=app(('zero',))
    for _ in range(c):t=app(('succ',),t)
    return t
def ev_term(t,x):
    return x[t[1]] if t[0]=='var' else ev_code(t[1],tuple(ev_term(s,x)for s in t[2]))
def ev_code(c,x):
    match c[0]:
        case 'zero':return 0
        case 'succ':return x[0]+1
        case 'add':return x[0]+x[1]
        case 'mul':return x[0]*x[1]
        case 'len':return x[0].bit_length()
        case 'msp':return x[0]>>x[1] if x[1]<x[0].bit_length() else 0
        case 'smash':return 1<<(x[0].bit_length()*x[1].bit_length())
        case 'compose':return ev_term(c[1],x)
        case 'notation':
            y,*args=x;g,h0,h1,b=c[1:]
            z=ev_code(g,args)
            if z>ev_code(b,(0,*args)):z=0
            u=0
            for bit in (bin(y)[2:] if y else ''):
                h=h1 if bit=='1' else h0
                z=ev_code(h,(z,u,*args))
                u=2*u+int(bit)
                if z>ev_code(b,(u,*args)):z=0
            assert u==y
            return z
        case _:raise ValueError(c)
def blend(p,q):
    a,b=p[1],q[1]
    return p[0] or q[0],a+b+a*b+4
def pr_term(t,x):
    return x[t[1]] if t[0]=='var' else pr_code(t[1],tuple(pr_term(s,x)for s in t[2]))
def pr_code(c,p):
    match c[0]:
        case 'zero':return False,0
        case 'succ':return p[0][0],p[0][1]+1
        case 'add'|'mul'|'smash':return blend(p[0],p[1])
        case 'len':return False,p[0][1]
        case 'msp':return p[0]
        case 'compose':return pr_term(c[1],p)
        case 'notation':return pr_code(c[4],p)
        case _:raise ValueError(c)
def measure(long,x):
    n=x.bit_length()
    return n.bit_length() if long else n
def fits(p,x):return measure(p[0],x)<=p[1]

# Exact Code.notation with no additional parameters:
# g()=0, h0(z,u)=z, h1(z,u)=msp(1,z), b(y)=1.
# This really scans every binary digit of a full physical receipt and
# computes its parity. The cap's own syntax ignores the long argument.
parity=notation(('zero',),compose(var(0)),
                compose(app(('msp',),const1(),var(0))),
                compose(const1()))
# Arbitrary long body into short cap. Recursion can copy its long
# prefix y into the intermediate z candidate; notation's native zero
# completion discards it whenever beyond the short constant cap.
longbody=notation(('zero',),compose(var(1)),
                  compose(app(('succ',),var(1))),compose(const1()))
# Actual long-cap notation constructs a marked legal CNF with one
# empty clause per input digit. Marked bits start from numeric marker
# 1 and append fixed block 000001 (little-endian value 32) below it.
# cap smash(prefix,128) has size 8*|prefix|+1 throughout.
extendClause=compose(app(('add',),app(('mul',),var(0),constant(64)),constant(32)))
longFormula=notation(compose(const1()),extendClause,extendClause,
                     compose(app(('smash',),var(0),constant(128))))
templates=(
    var(0), var(1), var(2),
    app(('len',),var(1)), app(('len',),var(2)),
    app(('msp',),var(0),var(2)),
    app(('smash',),var(0),var(2)),
    app(('len',),app(('smash',),var(0),var(1))),
    app(('add',),app(('len',),var(1)),app(('len',),var(2))),
    app(parity,var(1)),app(parity,var(2)),
    app(longbody,var(1)),app(longbody,var(2)),
    app(('mul',),app(parity,var(1)),app(('len',),var(2))),
    app(longFormula,var(2)),
)
def num(bits):
    # Numerical value of exact physical bit sequence; final marker 1 is
    # the most significant bit, i.e. full native word length is retained.
    return sum(int(b)<<i for i,b in enumerate(bits))
def code(yes):
    q=1;rs=[N.Row(q if yes else q+1,(0,)*5+(1,)*6)]* (4*3**5)
    E=N.serialize(tuple(rs),q,5)
    assert N.parse(E,5)==(q,tuple(rs))
    return E,(q,tuple(rs))
cases=terms=short=long=paritybits=receiptbits=clockbits=longbodysteps=legalLongBits=0
for F in [(),(0,0,0,0,0,1),tuple(N.encode_formula([[(0,False)]])),
          tuple(N.encode_formula([[(0,False)],[(0,True)]])),(1,0)]:
    sat=any(N.raw_verify(F,w)for h in range(2)for w in product((0,1),repeat=h))
    E,parsed=code(sat)
    q,rs=parsed
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)];M.step();rows.append(P.snap(M))
    assert M.s==(q if sat else q+1)
    Z=P.pack(E,F,rows)
    assert P.check_trace(E,P.mark(F),1,Z,sat,parsed)
    for d in [1,2,3,7,15,31,63,127,255,511,1023]:
        W=P.pack_clock(len(F),1,d)
        assert P.check_clock(len(F),1,d,W)
        z,w=num(Z),num(W)
        x=(d,z,w)
        # Two-level profile bound, short d and long Z,W.
        base=max(d.bit_length(),z.bit_length().bit_length(),w.bit_length().bit_length())
        pr=((False,base),(True,base),(True,base))
        assert all(fits(p,v)for p,v in zip(pr,x))
        for t in templates:
            p=pr_term(t,pr);v=ev_term(t,x)
            assert fits(p,v)
            short+=not p[0];long+=p[0];terms+=1
        assert ev_code(parity,(z,))==z.bit_count()%2
        assert ev_code(parity,(w,))==w.bit_count()%2
        assert pr_code(parity,(pr[1],))[0]==False
        # This is a real escaping long-cap path, not simply an invalid
        # raw output or a syntactic false positive.
        escaped=ev_code(longFormula,(w,))
        assert pr_code(longFormula,(pr[2],))[0]==True
        escapedBits=tuple((escaped>>i)&1 for i in range(escaped.bit_length()))
        want=(0,0,0,0,0,1)*w.bit_length()+(1,)
        assert escapedBits==want
        assert not N.raw_verify(escapedBits[:-1],())
        legalLongBits+=len(escapedBits)
        paritybits+=len(Z)+len(W)
        longbodysteps+=z.bit_length()+w.bit_length()
        receiptbits+=len(Z);clockbits+=len(W);cases+=1
print('actual native signed truth receipts',cases,'trace bits',receiptbits,'clock bits',clockbits)
print('actual formed constructor term profiles',terms,'short',short,'long',long,
      'full physical parity digit scans',paritybits,'capped long-body recursion steps',longbodysteps,'long-cap legal raw bits',legalLongBits)
# Finite chronological upper bound: actual profile source sees arbitrary
# long words but a short returned candidate envelope grows only by fixed
# arithmetic expression in the base budget. Large bounds symbolic here.
rounds=0
for a in [2,4,8,16,32,64,128]:
    b=a
    for i in range(8):
        p=pr_term(app(('smash',),app(('len',),var(1)),app(parity,var(2))),
                  ((False,b),(True,b),(True,b)))
        assert not p[0] and p[1]<=b*b+2*b+4
        b=p[1];rounds+=1
print('chronological fixed profile polynomial controls',rounds)
