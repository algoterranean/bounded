"""Actual mixed-prime shared Boolean labels, witness fibre join and native Q."""
from pathlib import Path
import itertools,collections
old=Path(__file__).resolve().parents[2]/'C2929_C2936/G2932/controls.py'
ctx={'__file__':str(old)}
exec(old.read_text().split('# Two-copy actual source relation')[0],ctx)
Q,N,raw,lit,packet,legal=(ctx[k] for k in ('Q','N','raw','lit','packet','legal'))
def clauses(n,pred):
    return [tuple(lit(i+1,not b) for i,b in enumerate(s))
            for s in itertools.product((0,1),repeat=n) if not pred(s)]
def A_ok(s):return (s[0]+s[1]+s[2])%2==0
def B_ok(s):return s[2]+2*s[3]==(s[0]+s[1])%3
def rootA(s):return s+((s[0]+s[1])%2,0)
def rootB(s):
    n=sum(s)%3;return s+(n%2,n//2,0)
A=[(1,-1)]+clauses(3,A_ok)+[(4,-4)]
B=[(1,-1)]+clauses(4,B_ok)+[(5,-5)]
def move(l):return lit(abs(l) if abs(l)<=2 else abs(l)+2,l>0)
def Crows(positive):
    return [(1,-1) if positive else (-1,1)]+A[1:]+[tuple(move(l) for l in c) for c in B[1:]]
def join(a,b):
    if a[:2]!=b[:2]:return ()
    return a+b[2:]
def projA(c):return c[:4]
def projB(c):return c[:2]+c[4:]
def val(F,w):return N.raw_verify(F,w)
counts=collections.Counter()
for add in (False,True):
    keys=list(map(raw,(A,B,Crows(add))))
    widths=(4,5,7)
    sats=[]
    for i,n in enumerate(widths):
        good=[]
        for w in itertools.product((0,1),repeat=n):
            if val(keys[i],w):good.append(w)
            counts['raw_Val']+=1
        sats.append(good)
    assert [len(g) for g in sats]==[8,8,16]
    # Two source-specific label sets; both keys have actual YES, but initial
    # labels have no matching pair unless extra root B label01 is supplied.
    seeds=[(0,rootA((0,0))),(0,rootA((0,1))),
           (1,rootB((1,0))),(1,rootB((1,1)))]
    if add:seeds.append((1,rootB((0,1))))
    tab={}
    def insert(i,w):
        assert val(keys[i],w);tab.setdefault((i,w[:2]),w)
    for i,w in seeds:insert(i,w)
    while True:
        before=len(tab)
        for (i,a),u in list(tab.items()):
            if i==0 and (1,a) in tab:insert(2,join(u,tab[1,a]))
            if i==2:insert(0,projA(u));insert(1,projB(u))
        if len(tab)==before:break
    selected={i:next((w for (j,l),w in tab.items() if i==j),None) for i in range(3)}
    signs=[selected[i] is not None for i in range(3)]
    assert signs==[True,True,add]
    # Negative prefix on C precisely when label closure has no C state.
    ctx['code'],ctx['parsed']=ctx['literal_code']((0,0,0))
    certs=[packet(k,selected[i]) for i,k in enumerate(keys)]
    assert [p.yes for p in certs]==signs
    # All semantic join/projection pairs (including labels outside source).
    for a,b in itertools.product(sats[0],sats[1]):
        z=join(a,b)
        assert val(keys[2],z)==(a[:2]==b[:2])
        counts['join_checks']+=1
        if z:
            assert projA(z)==a and projB(z)==b;counts['exact_projection']+=2
    # Every label allowed by actual closed source, every multiplicity there.
    for i,l in tab:
        for w in sats[i]:
            if w[:2]==l:
                assert legal(keys[i],certs[i],w)
                counts['source_Q']+=1
    for (i,l),a in list(tab.items()):
        if i!=0:continue
        for (j,k),b in list(tab.items()):
            if j!=1:continue
            z=join(a,b)
            assert legal(keys[2],certs[2],z)
            if z:assert (2,z[:2]) in tab
            counts['closure_join_Q']+=1
    # Select a genuine YES witness from a label outside closure instead:
    # on the no-overlap scenario, this defeats NO at C. This is why we
    # claim only a selected teacher policy, not arbitrary YES witnesses.
    if not add:
        u=selected[0];v=rootB(u[:2])
        assert (1,v[:2]) not in tab and val(keys[1],v)
        badTeacher=packet(keys[1],v)
        assert legal(keys[1],badTeacher,())
        z=join(u,tuple(Q.unmark(badTeacher.assignment)))
        assert val(keys[2],z) and not legal(keys[2],certs[2],z)
        counts['outside_label_breaks']+=1
    print('add shared label',add,'retained labels',sorted(tab),'signs',signs,
          'native support',[len(g) for g in sats])
print(dict(counts))
