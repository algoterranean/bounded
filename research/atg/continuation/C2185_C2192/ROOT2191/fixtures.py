"""Generate actual historical marked Q.val controls for the formed scanner."""
from pathlib import Path
import sys,itertools,random,json
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
def num(w): return sum(int(b)<<i for i,b in enumerate(w))
def mark(w): return bytes(Q.mark(w))
def enc(c): return mark(Q.N.encode_formula(c))
def expected(f,w):return Q.val(f,w)
cases=[]
# all payloads 0..6 with several assignment widths; adversarial malformed tokens
for n in range(7):
 for b in itertools.product((0,1),repeat=n):
  cases.append((mark(b),mark(())))
  cases.append((mark(b),mark((0,))))
rng=random.Random(2191)
for _ in range(80):
 n=rng.randrange(1,5)
 C=tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(0,5)))
 f=enc(C)
 w=mark(tuple(rng.randrange(2) for _ in range(n)))
 cases.append((f,w))
 # malformed width sentinel
 cases.append((f,b''))
 if f:
  a=bytearray(f);j=rng.randrange(max(1,len(f)-1));a[j]^=1
  if a[-1]:cases.append((bytes(a),w))
for n in range(5):
 f=enc((tuple((j,1) for j in range(n)),))
 for w in itertools.product((0,1),repeat=n):
  cases.append((f,mark(w)))
cases += [(b'',b''),(b'',mark(())),(enc(()),b''),(enc(()),mark(())),(enc(((),)),mark(()))]
cases=list(dict.fromkeys(cases))
triples=[(num(f),num(w),bool(expected(f,w))) for f,w in cases]
Path(__file__).with_name('fixtures.json').write_text(json.dumps(triples,separators=(',',':'))+'\n')
# Small direct Lean evaluator subset, representative of empty, malformed, positive and negative.
direct=sorted((t for t in triples if t[2]),key=lambda t:t[0].bit_length())[:5]+sorted((t for t in triples if not t[2]),key=lambda t:t[0].bit_length())[:5]
p=Path(__file__).with_name('Controls.lean')
p.write_text('namespace ROOT2191Controls\nopen ROOT2191 D2138Controls\ndef cases : List (Nat × Nat × Bool) := [\n'+',\n'.join(f'  ({f},{w},{str(v).lower()})' for f,w,v in direct)+'\n]\n#eval (cases.length, cases.all fun (f,w,v) => eagerCode valCode #[f,w] == (if v then 1 else 0))\nend ROOT2191Controls\n')
print('actual historical val fixtures',len(cases),'positive',sum(v for _,_,v in triples),'negative',sum(not v for _,_,v in triples))
