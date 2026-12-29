from pathlib import Path
import itertools, importlib.util,sys
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
def taut(c): return any((i,1-b) in c for i,b in c)
def norm(C): return tuple(sorted(set(tuple(sorted(set(c))) for c in C if not taut(c))))
def witness(F):
    C=raw.parse(F); assert C is not None
    return next((raw.mark(a) for a in itertools.product((0,1),repeat=raw.width(C))
                 if raw.verify(F,raw.mark(a))),None)
bases=[(((0,1),),),(((0,0),),),(((0,1),),((0,0),)),(((0,1),(1,1)),),((),),(((0,0),(1,1)),)]
def var(C, i):
    T=raw.TAG0 if i%2 else raw.TAG1
    body=tuple(reversed(C)) if i%2 else C
    return body+(T,)*(1+i%3)+(body[:1] if i%3 else ())
def tagged(j, parity, C):
    return raw.encode((raw.TAG1,)*(j-1)+(raw.TAG0,)+(raw.TAG1 if parity else raw.TAG0,)+(raw.DELIM,)+C)
def gettag(F):
    C=raw.parse(F)
    d=C.index(raw.DELIM); H=C[:d]
    assert len(H)>=2 and H[-2]==raw.TAG0
    assert all(c==raw.TAG1 for c in H[:-2])
    return len(H)-1,int(H[-1]==raw.TAG1)
def color(F,signs, dynamic, cutoff=4):
    j,b=gettag(F)
    for z in range(1,min(cutoff,4)+1):
        if z==4: return 4
        if z==j and b==(sum(signs[:z-1])%2 if dynamic else 0): return z
    return None # first matching phase is beyond cutoff
normal=0
for C in bases:
    F=raw.encode(C)
    for i in range(8):
        G=raw.encode(var(C,i))
        assert bool(witness(F))==bool(witness(G))
        assert norm(raw.parse(F))==norm(raw.parse(G))
        normal+=1
# The ideal sign array is independent of the public seed tuple; histories here
# are finite raw/witness-dependent toy data, not a native Q execution.
ALL=list(itertools.product((0,1),repeat=4))
def dialogue(pub,signs,cutoff=4,dynamic=False):
    schedule=[1,1,2,1,3,2,4,3,1] if dynamic or pub%2==0 else [1,1,3,1,4,3,1]
    anchors={}; seen={}; hist=[]; actual=[]; frontier=None
    for t,j in enumerate(schedule):
        if j not in anchors:
            # Depend on every prior actual canonical witness byte and toy history.
            info=sum((i+1)*v for i,v in enumerate(hist))
            anchors[j]=bases[(pub+7*j+info)%len(bases)]
        C=anchors[j]
        assert not dynamic or all(z in seen for z in range(1,j))
        b=sum(signs[:j-1])%2 if dynamic else 0
        F=tagged(j,b,var(C,t+pub))
        # Classification through cutoff never evaluates cutoff+1 sign.
        c=color(F,signs,dynamic,cutoff)
        v=witness(F); truth=int(v is not None)
        assert norm(raw.parse(F))==norm(C)
        if c is None:
            frontier=(j,truth,F); break
        assert c==j
        if c not in seen:
            assert not seen or max(seen)<c
            seen[c]=truth
        else: assert seen[c]==truth
        if signs[c-1]!=truth:return False,None,actual
        actual.append(F)
        hist.extend(F);hist.extend(v or ());hist.extend((c,truth))
    return True,frontier,actual
runs=maskchecks=good=lower=0
for dynamic in (False,True):
  for pub in range(12):
    prev=len(ALL)
    for j in range(1,5):
      prior=eligible=matched=now=0
      for s in ALL:
        p,front,_=dialogue(pub,s,j-1,dynamic); prior+=p
        e=p and front is not None and front[0]==j
        eligible+=e
        matched+=e and front[1]==s[j-1]
        q,_,_=dialogue(pub,s,j,dynamic); now+=q
        # Flip the current bit, check exact predecessor and eligibility mask
        # and truth at the frontier remain identical.
        ss=list(s);ss[j-1]^=1
        pp,ff,_=dialogue(pub,ss,j-1,dynamic)
        assert (p,front)==(pp,ff)
        maskchecks+=1
      assert prior==prev and 2*matched==eligible
      assert now==prior-eligible+matched
      assert 2*now>=prior
      prev=now; lower+=1
    assert prev>=1
    for s in ALL:
        p,_,keys=dialogue(pub,s,4,dynamic)
        if p:
            assert len(set(keys))>=4
            good+=1
        runs+=1
# Explicit two distinct opposite-truth formulas same tag invalidate guard.
a=tagged(1,0,bases[0]); b=tagged(1,0,bases[2])
assert color(a,ALL[0],False)==color(b,ALL[0],False)==1
assert witness(a) is not None and witness(b) is None
assert all(not (s[0]==bool(witness(a))==bool(witness(b))) for s in ALL)
print('actual raw normalization controls',normal)
print('ideal four-phase complete runs',runs,'passing',good,'exact predecessor-mask flip checks',maskchecks,'survival recurrences',lower)
print('opposite-polarity same-color barrier',1,'skipped-phase schedules',6)
