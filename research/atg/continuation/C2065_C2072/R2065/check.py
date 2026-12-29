from pathlib import Path
import itertools,importlib.util,sys
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
C=[(((0,1),),),(((0,0),),),(((0,1),),((0,0),)),(((1,1),(0,1)),),((),),(((1,1),),),(((1,0),(0,0)),)]
F=[raw.encode(c) for c in C]
def vals(f):
    return [raw.mark(a) for a in itertools.product((0,1),repeat=raw.width(raw.parse(f))) if raw.verify(f,raw.mark(a))]
V={f:vals(f) for f in F}
def default(f):return raw.mark((0,)*raw.width(raw.parse(f)))
def G(f,w,budget):
    if raw.verify(f,w):return w
    for a in itertools.islice(itertools.product((0,1),repeat=raw.width(raw.parse(f))),budget):
        v=raw.mark(a)
        if raw.verify(f,v):return v
    return None
def q1(pub):
    f=F[pub%len(F)]
    return f,default(f)
def packet(pub,f,s,v):
    return (f,s,v,(pub%2,*f,s,pub//2%2)) # synthetic core; same e across experiments
def q2(pub,z1):
    f=z1[0]
    if pub%7==0 and V[f]:return f,V[f][0]
    if pub%7==1:return f,default(f)
    j=(pub+z1[1]+sum(z1[2] or ())+sum(z1[3]))%len(F)
    f2=F[j]
    if f2==f:f2=F[(j+1)%len(F)]
    return f2,default(f2)
def q3(pub,z1,z2):
    f=z1[0]; v=z2[2]
    # Controlled examples: all-witness transport, avoidable canonical upgrade,
    # and arbitrary full witness-dependent alternate queries.
    up=bool(V[f]) and (pub%5==0 or (pub%5==1 and (not v or v[0]==0))
                         or (pub%5==2 and not v))
    if up:return f,V[f][-1]
    j=(pub+sum(z2[0])+sum(z2[3])+sum((k+1)*b for k,b in enumerate(v or ())))%len(F)
    g=F[j]
    if g==f:g=F[(j+1)%len(F)]
    return g,default(g)
def first(pub,s,budget):
    f,w=q1(pub); v=G(f,w,budget)
    return (f,w,v,packet(pub,f,s[0],v if s[0] else None))
def native(pub,s,budget,f):
    f1,w,v,z1=first(pub,s,budget)
    if f==f1:return s[0]
    if s[0] and v is None:return s[2]
    f2,w2=q2(pub,z1)
    return s[1] if f==f2 and f2!=f1 else s[2]
def upgrade(f1,pair):return pair[0]==f1 and raw.verify(f1,pair[1])
def test(pub,s,budget,cutoff,mode):
    f1,w1,v,z1=first(pub,s,budget)
    H=bool(V[f1]) and v is None
    if mode=='hidden':
        if not H:return 'mask',None
        if cutoff==0:return 'frontier',(0,0)
        if s[0]:return 'wrong',None
        assert not raw.verify(f1,w1)
    else:
        if H:return 'mask',None
        if cutoff==0:return 'frontier',(0,int(bool(V[f1])))
        if s[0]!=bool(V[f1]):return 'wrong',None
    f2,w2=q2(pub,z1)
    if f2==f1:
        if mode=='hidden' and upgrade(f1,(f2,w2)):return 'direct',None
        z2=z1
    else:
        t=int(bool(V[f2]))
        if cutoff<=1:return 'frontier',(1,t)
        actual=native(pub,s,budget,f2);assert actual==s[1]
        if actual!=t:return 'wrong',None
        if t:
            if mode=='hidden':
                fiber=[w for w in V[f2] if not upgrade(f1,q3(pub,z1,packet(pub,f2,1,w)))]
                if not fiber:
                    assert all(upgrade(f1,q3(pub,z1,packet(pub,f2,1,w))) for w in V[f2])
                    return 'transport',len(V[f2])
                v2=fiber[0]
            else:v2=V[f2][0]
        else:v2=None
        z2=packet(pub,f2,actual,v2)
    f3,w3=q3(pub,z1,z2)
    if mode=='hidden' and upgrade(f1,(f3,w3)):return 'direct',None
    if f3==f1 or f3==f2:
        return 'complete',None
    t=int(bool(V[f3]))
    if cutoff<=2:return 'frontier',(2,t)
    actual=native(pub,s,budget,f3);assert actual==s[2]
    return ('complete' if actual==t else 'wrong'),None
ALL=list(itertools.product((0,1),repeat=3))
counts={'direct':0,'transport':0,'complete':0,'wrong':0,'mask':0}
flips=recurrences=transport_witnesses=0
for pub in range(140):
  for b in [0,1,2]:
    for mode in ('hidden','replayable'):
      prior=sum(test(pub,s,b,0,mode)[0]!='mask' for s in ALL)
      for stage in range(3):
        eligible=hits=after=0
        for s in ALL:
          status,detail=test(pub,s,b,stage,mode)
          assert status!='frontier' or detail[0]>=stage
          elig=status=='frontier' and detail[0]==stage
          eligible+=elig;hits+=elig and s[stage]==detail[1]
          sp=list(s);sp[stage]^=1
          assert test(pub,sp,b,stage,mode)==(status,detail)
          flips+=1
          out,_=test(pub,s,b,stage+1,mode)
          after+=out not in ('mask','wrong')
        assert eligible==2*hits
        assert after==prior-eligible+hits and after*2>=prior
        recurrences+=1;prior=after
      for s in ALL:
        status,detail=test(pub,s,b,3,mode)
        if mode=='hidden':
            counts[status]+=1
            if status=='transport':transport_witnesses+=detail
assert counts['transport'] and counts['direct'] and counts['complete']
print('same-code hidden runs',sum(counts.values()),counts)
print('transport all-valid-fiber checked witnesses',transport_witnesses)
print('ideal sign mask flips',flips,'exact recurrences',recurrences)
