import itertools,sys,importlib.util
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
def rootrank(P,x,B):
    seen=[x]
    for _ in range(B+1):
        y=seen[-1]
        z=P[y]
        if z is None:return y,len(seen)-1,'base'
        if z in seen:
            if len(seen)>B:return None
            cyc=seen[seen.index(z):]
            root=min(cyc)
            return root,seen.index(root),'cycle'
        if len(seen)>B:return None
        seen.append(z)
    return None
graphs=orbits=drops=cyclebreaks=long=0
for k in range(1,6):
    for P in itertools.product([None,*range(k)],repeat=k):
        graphs+=1
        for B in range(1,k+1):
            for x in range(k):
                rr=rootrank(P,x,B);orbits+=1
                if rr is None:long+=1;continue
                root,r,kind=rr
                if r==0:
                    assert x==root
                    cyclebreaks+=kind=='cycle'
                    continue
                z=P[x];assert z is not None
                nxt=rootrank(P,z,B);assert nxt is not None
                assert nxt==(root,r-1,kind)
                drops+=1
# Actual raw example: first witnesses encode returning target index.
F1=raw.encode((((2,0),(2,1)),))
F=[raw.encode(c) for c in [(((0,1),),),(((0,1),),((0,0),)),(((1,0),),),(((1,1),),)]]
def vals(f):
    return [raw.mark(a) for a in itertools.product((0,1),repeat=raw.width(raw.parse(f))) if raw.verify(f,raw.mark(a))]
V={f:vals(f) for f in [F1,*F]}
def invalid(f):
    for a in itertools.product((0,1),repeat=raw.width(raw.parse(f))):
        w=raw.mark(a)
        if not raw.verify(f,w):return w
    raise AssertionError()
def witnessbit(i):return raw.mark(tuple((i>>j)&1 for j in range(3)))
assert len(V[F1])==8
# Independent actual-native-sign stand-in: graph is defined by first witness W2,
# second full packet used by W3. All physical cores below are explicitly toy.
auth=passes=checks=roots=0
for P in itertools.product([None,*range(4)],repeat=4):
  for B in [1,2,4]:
    for fallback in [0,1]:
      def solver(i):
        rr=rootrank(P,i,B)
        if rr is None or rr[1]==0:return fallback,None
        prev=P[i];assert prev is not None
        # Source W2 from returned first witness sends exactly predecessor.
        v1=witnessbit(i);assert raw.verify(F1,v1)
        z1=(F1,1,v1,('toy-first',))
        f2=F[prev];w2=invalid(f2)
        sign2,_=solver(prev)
        v2=V[f2][0] if sign2 and V[f2] else None
        ok2=(v2 is not None) if sign2 else not raw.verify(f2,w2)
        if not ok2:return fallback,None
        z2=(f2,sign2,v2,('toy-prefix',prev,sign2))
        # W3 reads first witness bits and full synthetic second packet.
        j=sum(bit<<k for k,bit in enumerate(z1[2][:-1]))
        assert j==i and z2[0]==F[prev]
        w3=V[F[j]][0] if V[F[j]] and (i+sign2)%2==0 else invalid(F[j])
        return int(raw.verify(F[j],w3)),(z1,z2,w3)
      for i in range(4):
        s,prefix=solver(i);checks+=1
        if prefix is None:
            roots+=1;continue
        auth+=1
        z1,z2,w3=prefix
        assert z1[1] and raw.verify(F1,z1[2])
        s2,_=solver(P[i]);assert s2==z2[1]
        assert (raw.verify(z2[0],z2[2]) if s2 else not raw.verify(z2[0],invalid(z2[0])))
        assert (raw.verify(F[i],w3) if s else not raw.verify(F[i],w3));passes+=1
# Conditional Cert_W shape: first two positive valid prefixes, third raw is an
# unresolved target under same sign; winning test is actual local feasibility.
certs=counterexamples=0
for f2 in F:
  if not V[f2]:continue
  for f3 in F:
    if f2==f3:continue
    for v1 in V[F1]:
      for v2 in V[f2]:
        assert raw.verify(F1,v1) and raw.verify(f2,v2)
        # Cert checker does not inspect or simulate any third core.
        shape=True
        if V[f3]:
            counterexamples+=1 # positive F3 refutes alleged winning premise
            assert shape and raw.verify(f3,V[f3][0])
        else:
            certs+=1
            assert shape and not V[f3]
print('functional graphs',graphs,'orbit classifications',orbits,'rank drops',drops,'cycle roots',cyclebreaks,'undetected',long)
print('actual raw returning solver toy contexts',checks,'authenticated matches',auth,'all Q local pass',passes,'fallback cases',roots)
print('negative certificate conditional contexts',certs,'SAT target counterexamples to toy winning premise',counterexamples)
constant_orbits=0
for k in range(2,8):
  for c in range(k):
    others=[i for i in range(k) if i!=c]
    for bits in itertools.product((0,1),repeat=k):
      P=[c if b else None for b in bits]
      for x in others:
        if P[x] is not None:
          rr=rootrank(P,x,2)
          assert rr is not None and rr[0]==c and rr[1]==1
          constant_orbits+=1
print('constant-second-image fresh activated orbits',constant_orbits)
