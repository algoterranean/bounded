"""Cross-execute actual exported G2036 exact local factors over every paid
prefix of the real physical receipt arrays; also new formed U and clock.
Reuse the exact G2036 independent AST evaluator, not a hand-written checker.
"""
from pathlib import Path
import re
p=Path(__file__).resolve()
base=p.parents[2]/'C2033_C2040/G2036'
s=(base/'replay_export.py').read_text();exec(s[:s.index('codes=[parse')])
f=Path('/tmp/D2042-codes.txt');codes=[parse(t) for t in f.read_text().splitlines()]
assert len(codes)==8
scans=locals_checked=invalid=0
for l in (base/'Checks.lean').read_text().splitlines():
 m=re.fullmatch(r'\((\d+),#\[([^]]*)\],(\d+)\),?',l)
 if not m or int(m[1]) not in (6,7):continue
 tag=int(m[1]);a=tuple(map(int,m[2].split(',')));expected=int(m[3]);si=tag-6;fac=2+2*si;lc=a[0].bit_length();v=1
 for i in range(lc):
  prefix=(1<<i)-1
  old=ev(codes[si],(prefix,)+a[1:]);assert old==v
  u=ev(codes[fac],(old,prefix)+a[1:]);w=ev(codes[fac+1],(old,prefix)+a[1:]);assert u in(0,1) and w in(0,1)
  v*=u*w
  assert ev(codes[si],((1<<(i+1))-1,)+a[1:])==v
  locals_checked+=2
 assert ev(codes[si],a)==v
 if expected:assert v==1
 else:invalid+=1 # frame-only malformed may have a good local scan
 scans+=1
for d in range(1,25):
 assert ev(codes[6],((1<<(d+1))-1,))==(1<<(28*d+41))-1
 for b,t in [(2,11),(3,54),(7,97)]:
  v=1
  for _ in range(d):v=min(t,b*v)
  assert ev(codes[7],((1<<d)-1,b,t))==v
print('actual exported paid proof/goal scans',scans,'local factor checks',locals_checked,'malformed receipt/goal fixtures',invalid,'formed U/clock pairs',24*3)
