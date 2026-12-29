"""Replay exact historical intrinsic formation+evaluator blocks in Std.
Only Nat.size (Mathlib) supplied by standard binary-log definition; msp
uses safe shiftRight instead of allocating arbitrary 2^k. All code
constructors, evalCode, capValue and recValue from historical sources."""
from pathlib import Path
base=Path(__file__).resolve().parents[3]/'formalization'
s=(base/'BinaryPVFormation.lean').read_text()
block=s[s.index('abbrev Args'):s.index('theorem push_tail')]
body=Path(__file__).with_name('FormedReceipt.lean').read_text().split('\n',1)[1]
p=Path('/tmp/G2036-formed.lean')
p.write_text('''import Std
namespace Nat
def size (n : Nat) : Nat := if n=0 then 0 else n.log2+1
end Nat
namespace ATG.BinaryPVCut
def msp (x k : Nat) : Nat := x.shiftRight k
def smash (x y : Nat) : Nat := 2^(x.size*y.size)
end ATG.BinaryPVCut
namespace ATG.BinaryPVFormation
'''+block+'''
end ATG.BinaryPVFormation
'''+body)
print('historical Args/Code/Term/capValue/recValue/evalCode blocks verbatim, standard Nat.size and right-shift adapter')
