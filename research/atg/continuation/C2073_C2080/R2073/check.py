from pathlib import Path
import itertools,importlib.util,sys
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
forms=[(((1,1),),),(((0,1),),),(((0,0),),),(((1,1),),((1,0),)),(((2,1),),),(((2,1),),((2,0),)),(((2,1),(0,1)),),(((2,0),),((2,1),),((1,0),))]
F=[raw.encode(c) for c in forms]
def vals(f):
    return [raw.mark(a) for a in itertools.product((0,1),repeat=raw.width(raw.parse(f))) if raw.verify(f,raw.mark(a))]
V={f:vals(f) for f in F}
def default(f):return raw.mark((0,)*raw.width(raw.parse(f)))
def C(f,pub):
    # Sound known width <=1 and optionally recognize an actual contradiction.
    if raw.width(raw.parse(f))<=1 or (pub%2==0 and f==F[3]):return int(bool(V[f]))
    return None
def q1(pub):return F[0],default(F[0])
def pack(pub,f,s,v):return (f,s,v,(pub%2,*f,s,pub//2%2)) # toy genuine-data pattern
def q2(pub,z1):
    v=z1[2]; assert v in V[z1[0]]
    k=pub%6
    if k==0 and v[0]==0:f=F[1] # cheap for at least one first witness
    elif k==1:f=F[3]           # all false if unresolved
    elif k==2:f=F[4] if v[0] else F[5] # mixed witness-dependent truth
    elif k==3:f=F[4]           # always true
    elif k==4:f=F[5]           # all false
    else:f=F[6] if v[0] else F[7]
    return f,default(f)
def q3(pub,z1,z2):
    # Policies with universal polarity reversal on some seed contexts;
    # other policies depend on every witness/core bit and may allow pass.
    if pub%5 in (0,1):
        f=F[7] if z2[1] else F[6]
        if f==z2[0]:f=F[5] if z2[1] else F[4]
        w=V[f][-1] if V[f] else default(f)
    else:
        score=sum((i+1)*b for i,b in enumerate((*z1[2],*z2[0],*(z2[2] or ()),*z2[3])))
        f=F[(pub+score)%len(F)]
        w=V[f][0] if V[f] and score%2 else default(f)
    return f,w
def sign(f,pub,s1,b):
    if f==F[0]:return s1
    c=C(f,pub)
    return b if c is None else c
def responses(pub,f,w,s1,b,stored=None):
    if stored is not None:
        if stored[1] or not raw.verify(f,w):return [stored]
        return []
    h=sign(f,pub,s1,b)
    if h:return [pack(pub,f,h,v) for v in V[f]]
    return [] if raw.verify(f,w) else [pack(pub,f,h,None)]
def pass3(pub,z1,z2,b):
    f3,w3=q3(pub,z1,z2)
    old=z1 if f3==z1[0] else (z2 if f3==z2[0] else None)
    return bool(responses(pub,f3,w3,1,b,old))
def cheap(pub,f):return f==F[0] or C(f,pub) is not None
counts={'Y':0,'E':0,'P':0,'positiveFork':0,'negativeFork':0,'ordinaryAllPass':0}
cheapMasks=maskCoverage=positivePairs=negativePairs=winningLike=0
for pub in range(180):
    f1,w1=q1(pub);assert V[f1] and not raw.verify(f1,w1)
    Z1=[pack(pub,f1,1,v) for v in V[f1]]
    E=any(cheap(pub,q2(pub,z)[0]) for z in Z1)
    P=any(V[q2(pub,z)[0]] for z in Z1)
    # Existential feasible-sign masks on cheap W2 paths; no h3 queried
    Pbit=[]
    for b in [0,1]:
        feasible=False
        for z1 in Z1:
            f2,w2=q2(pub,z1)
            if not cheap(pub,f2):continue
            for z2 in responses(pub,f2,w2,1,b,z1 if f2==f1 else None):
                feasible |= pass3(pub,z1,z2,b)
        Pbit.append(feasible);cheapMasks+=1
    assert not E or any(Pbit)
    maskCoverage+=E
    for b in [0,1]:
        counts['Y']+=1;counts['E']+=E;counts['P']+=P and not E
        complete=any(pass3(pub,z1,z2,b) for z1 in Z1 for f2,w2 in [q2(pub,z1)]
                     for z2 in responses(pub,f2,w2,1,b,z1 if f2==f1 else None))
        assert not Pbit[b] or complete
        counts['ordinaryAllPass']+=complete
        if E or b!=P:continue
        # All first witnesses fresh unresolved; this is an actual matching fork.
        assert all(not cheap(pub,q2(pub,z)[0]) for z in Z1)
        counts['positiveFork' if P else 'negativeFork']+=1
        if complete:continue
        winningLike+=1
        for z1 in Z1:
            f2,w2=q2(pub,z1);assert C(f2,pub) is None and f2!=f1
            if P:
                for v2 in V[f2]:
                    z2=pack(pub,f2,1,v2);f3,w3=q3(pub,z1,z2)
                    assert f3 not in (f1,f2) and C(f3,pub) is None and not V[f3]
                    positivePairs+=1
            else:
                assert not V[f2]
                z2=pack(pub,f2,0,None);f3,w3=q3(pub,z1,z2)
                assert f3 not in (f1,f2) and C(f3,pub) is None
                assert raw.verify(f3,w3)
                negativePairs+=1
assert positivePairs and negativePairs and maskCoverage
print('same-code hidden-YES ideal contexts',counts)
print('cheap-second existential masks',cheapMasks,'coverage',maskCoverage)
print('matching fork no-complete cases',winningLike,'universal positive witness pairs',positivePairs,'universal negative first witnesses',negativePairs)
