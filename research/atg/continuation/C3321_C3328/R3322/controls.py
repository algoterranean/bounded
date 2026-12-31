"""Actual two-query source fixture and advice replay. NOT a globally winning
teacher or real O timeout. Actual packed history/clock/Val verifier used."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def make(mapping):
    pref={()}
    for s in mapping:pref.update(s[:i]for i in range(len(s)+1))
    p=sorted(pref,key=lambda x:(len(x),x));idx={x:i+1 for i,x in enumerate(p)}
    loop=len(p)+1;q=loop+1;rows=[]
    for s in range(q):
        for a in range(4):
            for _ in range(3**5):
                mv=1
                if s==0 and a==0:ds=idx[()];mv=2
                elif s==loop or s==0:ds=loop
                else:
                    k=p[s-1]
                    if a in (1,2) and k+(a-1,) in idx:ds=idx[k+(a-1,)];mv=2
                    elif a==3 and k in mapping:ds=q if mapping[k] else q+1
                    else:ds=loop
                rows.append(N.Row(ds,(0,)*5+(mv,)+(1,)*5))
    E=N.serialize(rows,q,5);return E,N.parse(E,5)
def run(E,p,F,d,w):
    q,rows=p;m=N.Machine(F,5,q,lambda s,a,W:rows[N.scan_index(s,a,W)])
    hist=[Q.snap(m)]
    while m.s<q and m.t<(len(F)+2)**d:m.step();hist.append(Q.snap(m))
    assert m.s in (q,q+1)
    return Q.build(E,F,hist,d,w)
def fixture(w):
    C=[[(i,b)]for i,b in enumerate(w)]
    f=tuple(N.encode_formula(C))
    g=tuple(N.encode_formula(C+ [[(0,True),(0,False)]]))
    E,p=make({f:True,g:False});d=2;u=Q.mark((1,)*d)
    z1=run(E,p,f,d,w);assert Q.check_q(E,Q.mark(f),u,Q.mark(()),z1,p)
    z2=run(E,p,g,d,());assert Q.check_q(E,Q.mark(g),u,Q.mark(()),z2,p)
    observed=tuple(Q.unmark(z1.assignment))
    assert not Q.check_q(E,Q.mark(g),u,Q.mark(observed),z2,p)
    # Decoder receives F2, not F1/history. Enumerate all potential observations;
    # validate on original actual F2 before returning (no branch selection).
    menu=list(product((0,1),repeat=len(observed)))
    good=[a for a in menu if N.raw_verify(g,a)]
    assert good==[tuple(w)] and observed in good
    return 3,len(menu),len(z1.trace),len(z2.trace)
total=[0]*4
for w in [(0,),(1,),(0,1),(1,0),(1,0,1)]:
    z=fixture(w)
    print('native conditional observation fixture width',len(w),'Q/menu/history1/history2',z)
    total=[a+b for a,b in zip(total,z)]
print('native totals',total)
# Advice count/product arithmetic and stage absorption as finite controls.
nchecks=0
for n in range(2,21):
    for b in range(1,8):
        menu=n**b;per=n**b;assert menu*per==n**(b+b)
        stage=menu*per
        for A in range(1,4):
            assert (n+stage)**A<=n**((b+b+1)*A)
            nchecks+=1
print('advice menu budget controls',nchecks)
# Actual toy native unary decision diagonal. Tiny time caps only; not
# evidence of asymptotic hardness or proof of PA totality.
def simple(dest,q=1):
    E=N.serialize([N.Row(dest,(0,)*5+(1,)+(1,)*5)for _ in range(q*4*3**5)],q,5)
    return N.parse(E,5)
cand=[simple(1),simple(2),simple(0)]
done=0
for d in range(1,13):
    C=cand[d%3];F=(1,)*d;q,rows=C
    m=N.Machine(F,5,q,lambda s,a,W:rows[N.scan_index(s,a,W)])
    for _ in range(d+2):
        if m.s>=q:break
        m.step()
    bit=None if m.s<q else (m.s==q)
    projected=False if bit is None else not bit
    assert bit is None or projected!=bit
    done+=1
print('actual finite projected-bit diagonal controls',done)
