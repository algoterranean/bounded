"""Actual guarded canonical replay, cache and repeat-upgrade controls."""
from pathlib import Path
import sys,itertools,random
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N=Q.N;P=Q.P
sys.path.insert(0,str(root/'C1505_C1512/A1510'))
import closure2sat as raw
rng=random.Random(2166)
stats=dict(actual_machines=0,canonical_packet_builds=0,physical_steps=0,packed_bits=0,
           yes_reuse_checks=0,no_reuse_checks=0,repeat_upgrade_checks=0,
           forged_sign_rejected=0,adaptive_sources=0,expanded_replies=0,
           false_guards=0,known_skips=0,cached_yes=0,cached_no=0,
           fresh_asks=0,upgrade_terminals=0,fresh_failures=0,complete_paths=0,
           exact_history_comparisons=0)
def canon(F):
 C=raw.parse(F)
 if C is None:return None
 D=set()
 for c in C:
  s=frozenset(c)
  if any((v,1-b) in s for v,b in s):continue
  D.add(s)
 names=sorted({v for c in D for v,b in c});idx={v:i for i,v in enumerate(names)}
 return bytes(raw.encode(tuple(sorted(tuple(sorted((idx[v],b) for v,b in c)) for c in D))))
def can(F):return canon(F)==F
def machine(q,yes):
 rows=[N.Row(s+1 if s+1<q else q if yes else q+1,(1,0,2,0,1,2,2,0,1,2,1))
       for s in range(q) for a in range(4) for W in itertools.product(range(3),repeat=5)]
 return N.serialize(rows,q,5)
def witness(F):
 C=raw.parse(F);n=raw.width(C)
 for a in itertools.product((0,1),repeat=n):
  w=bytes(raw.mark(a))
  if Q.val(F,w):return w
 return None
pool0=[(),((),),(((0,1),),),(((0,0),),),(((1,1),),),(((0,1),(0,0)),),(((0,1),),((0,1),)),(((0,1),(1,0)),)]
pool=list(dict.fromkeys([bytes(raw.encode(C)) for C in pool0]+[b'',b'\x01\x00']))
pool+=list(dict.fromkeys(canon(F) for F in pool if canon(F) is not None and canon(F) not in pool))
cans=[F for F in pool if can(F)]
assert cans and any(not can(F) for F in pool)
for yes in (False,True):
 E=machine(3,yes);ep=N.parse(E,5);U=Q.mark((1,)*3);packets={}
 stats['actual_machines']+=1
 for F in cans:
  w=witness(F)
  if yes and w is None:continue
  rawF=Q.unmark(F);q,rows=ep;M=N.Machine(rawF,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
  R=[P.snap(M)]
  while M.s<q:M.step();R.append(P.snap(M))
  rec=P.build(E,rawF,R,3,Q.unmark(w) if yes else None);z=bytes(Q.packet(rec))
  assert Q.qcheck(E,U,F,b'',z,ep);packets[F]=z
  stats['canonical_packet_builds']+=1;stats['physical_steps']+=rec.t;stats['packed_bits']+=len(z)
  C=raw.parse(F);n=raw.width(C)
  candidates=[b'',bytes(raw.mark(()))]+[bytes(raw.mark(a)) for a in itertools.product((0,1),repeat=n)]
  for c in candidates:
   accept=Q.qcheck(E,U,F,c,z,ep)
   if yes:assert accept;stats['yes_reuse_checks']+=1
   elif Q.val(F,c):
    assert not accept;stats['repeat_upgrade_checks']+=1
    # Attempt to reframe the same genuine physical trace as opposite sign
    # and supply the actual valid challenge as YES field; exact checker rejects.
    fields=Q.fields(z);fields[1]=bytearray([1]);fields[4]=bytearray(c)
    bad=bytearray()
    for x in fields:bad.extend(Q.frame(x))
    bad=Q.mark(bad);assert not Q.qcheck(E,U,F,c,bad,ep);stats['forged_sign_rejected']+=1
   else:assert accept;stats['no_reuse_checks']+=1
 def passQ(F,w,z):return not can(F) or Q.qcheck(E,U,F,w,z,ep)
 def teacher(F,w):
  if not can(F):return b''
  z=packets.get(F)
  return z if z is not None and passQ(F,w,z) else None
 # Known-safe response table for one canonical raw with actual packet.
 known=set(list(packets)[:1])
 for game in range(400):
  salt=rng.getrandbits(32)
  def source(i,h):
   # Fixed finite ordinary source uses all previous original reply bytes,
   # not a sign-only forecast. Select canonical or false guard, then
   # either actual known witness or invalid challenge.
   zscore=sum(sum((j+1)*b for j,b in enumerate(z)) for f,w,z in h)
   fi=(salt+i*3+zscore)%len(pool);F=pool[fi]
   w=witness(F) if can(F) and ((salt>>i)^zscore)&1 else None
   return F,(w if w is not None else b'')
  def original():
   h=[]
   for i in range(7):
    F,w=source(i,h);z=teacher(F,w)
    if z is None:return h,(i,F,w)
    assert passQ(F,w,z);h.append((F,w,z))
   return h,None
  def pruned():
   h=[];cache={};fresh=set()
   for i in range(7):
    F,w=source(i,h)
    if not can(F):z=b'';stats['false_guards']+=1
    elif F in cache:
     z=cache[F]
     if Q.fields(z)[1][0]:stats['cached_yes']+=1
     elif not Q.val(F,w):stats['cached_no']+=1
     else:
      assert teacher(F,w) is None
      stats['upgrade_terminals']+=1;return h,(i,F,w)
    elif F in known and (z:=teacher(F,w)) is not None:
     stats['known_skips']+=1
    else:
     assert F not in fresh;fresh.add(F);stats['fresh_asks']+=1;z=teacher(F,w)
     if z is None:stats['fresh_failures']+=1;return h,(i,F,w)
    assert passQ(F,w,z)
    if can(F):cache.setdefault(F,z)
    h.append((F,w,z));stats['expanded_replies']+=1
   stats['complete_paths']+=1;return h,None
  assert original()==pruned()
  stats['exact_history_comparisons']+=1;stats['adaptive_sources']+=1
print(stats)
