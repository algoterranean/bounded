from pathlib import Path
import itertools,importlib.util,sys
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
C=[(((0,1),),),(((0,0),),),(((0,1),),((0,0),)),(((1,1),(0,1)),),((),),(((1,1),),((0,1),))]
F=[raw.encode(c) for c in C]
def all_w(f):
    return [raw.mark(a) for a in itertools.product((0,1),repeat=raw.width(raw.parse(f))) if raw.verify(f,raw.mark(a))]
V={f:all_w(f) for f in F}
def G(f,w,budget):
    if raw.verify(f,w):return w
    for a in itertools.islice(itertools.product((0,1),repeat=raw.width(raw.parse(f))),budget):
        wa=raw.mark(a)
        if raw.verify(f,wa):return wa
    return None
def query(pub,i,pack):
    # Depend on the entire preceding witness and toy raw/history bytes.
    data=[b for f,s,w,h in pack for b in (*f,s,*(w or ()),*h)]
    q=(pub+3*i+sum((k+1)*b for k,b in enumerate(data)))%len(F)
    if i>0 and (pub+i)%4==0:q=F.index(pack[0][0])
    f=F[q]
    w=(V[f][-1] if V[f] and (pub+i+sum(data))%3==0 else raw.mark((0,)*raw.width(raw.parse(f))))
    return f,w
def packet(f,s,w,pub):
    # Toy physical core depends on exact public seed/actual raw/sign only.
    return (f,s,w,(pub%2,*f,s,pub//2%2))
def native(target,pub,signs,budget):
    r=len(signs);pack=[];saved={}
    for i in range(r-1):
        f,w=query(pub,i,pack)
        if f==target:return signs[i]
        if i==r-2:break
        if f in saved:z=saved[f]
        else:
            # Earliest fresh stage is known for this own replay.
            s=signs[i]
            v=G(f,w,budget) if s else None
            if s and v is None:return signs[-1]
            z=packet(f,s,v,pub);saved[f]=z
        pack.append(z)
    return signs[-1]
def replay(pub,signs,budget,cutoff,discard_first_hidden=False):
    r=len(signs);pack=[];saved={};stage=None
    for i in range(r):
        f,w=query(pub,i,pack)
        sat=bool(V[f])
        if f in saved:
            z=saved[f]
            assert z[1]==sat
            assert native(f,pub,signs,budget)==z[1]
            pack.append(z);continue
        if i>=cutoff:return 'frontier', (i,f,w,sat),pack
        early=i<r-2
        v=G(f,w,budget) if early and sat else (V[f][0] if sat else None)
        if early and sat and v is None:
            return ('discard' if discard_first_hidden and i==0 else 'hidden'),(i,f,w,sat),pack
        actual=native(f,pub,signs,budget)
        assert actual==signs[i]
        if actual!=sat:return 'wrong',(i,f,w,sat),pack
        z=packet(f,actual,v,pub);saved[f]=z;pack.append(z)
    return 'complete',None,pack
runs=hidden=passed=flips=recurrences=0
for r in [3,4,5]:
  ALL=list(itertools.product((0,1),repeat=r))
  for pub in range(16):
    for budget in [0,1,2,4]:
      previous=len(ALL)
      for i in range(r):
        prior=eligible=matched=after=0
        for s in ALL:
          kind,bf,_=replay(pub,s,budget,i)
          p=kind!='wrong';prior+=p
          e=(kind=='frontier' and bf[0]==i and not (i<r-2 and bf[3] and G(bf[1],bf[2],budget) is None))
          eligible+=e
          matched+=e and s[i]==bf[3]
          nextkind,_,_=replay(pub,s,budget,i+1)
          after+=nextkind!='wrong'
          sf=list(s);sf[i]^=1
          kind2,bf2,_=replay(pub,sf,budget,i)
          assert (kind,bf)==(kind2,bf2)
          flips+=1
        assert prior==previous and eligible==2*matched
        assert after==prior-eligible+matched and 2*after>=prior
        previous=after;recurrences+=1
      assert previous>=1
      for s in ALL:
        kind,_,_=replay(pub,s,budget,r)
        hidden+=kind=='hidden';passed+=kind=='complete';runs+=1
      if r==3:
        f,w=query(pub,0,[])
        R=(not V[f]) or G(f,w,budget) is not None
        # First-replayable selection is independent of all ideal signs.
        q=sum(replay(pub,s,budget,r,True)[0]=='complete' for s in ALL)
        if R: assert q>=1
        else: assert q==0
print('actual raw causal recovery ideal runs',runs,'absorbed hidden positives',hidden,'complete passing',passed)
print('current-bit predecessor flips',flips,'exact survival recurrences',recurrences)
print('three-round first-replayability tests',16*4)
