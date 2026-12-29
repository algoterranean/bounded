"""Adapt the exact previous historical notation proof to a meta-parameter
H:Code 7. This is a genuine instantiated term proof, not a new axiom."""
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2177_C2184/R2177/RowObject.lean'
s=p.read_text()
chunks=[
 s[s.index('theorem rowLoop_zero '):s.index('-- Exact local recurrence')],
 s[s.index('theorem rowLoopStepSub '):s.index('def rowFit ')],
]
import re
def adapt(t):
 # old local bound/base and generic appY substitution are exactly reused
 for a,b in [('rowLoopStepSub','walkStepSub'),('rowLoop_digit','walk_digit'),('rowLoop_congr','walk_congr'),('rowLoop_half','walk_half'),('rowLoop_zero','walk_zero')]:
  t=t.replace(a,b)
 t=t.replace('rowStepT','stepT H').replace('rowLoopT','walkT H')
 t=re.sub(r'\browStep\b','H',t)
 t=re.sub(r'\browLoop\b','(walkCode H)',t)
 # simp lists are expressions; cannot use function application as a rewrite
 t=t.replace('walkT H,','walkT,').replace('walkT H]','walkT]').replace('stepT H,','stepT,').replace('(walkCode H),','walkCode,')
 t=t.replace('unfold appStep stepT H','unfold appStep stepT')
 return t
header='''import R2177RowObject
namespace G2188Walk
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154 R2169 R2177
noncomputable section
set_option maxHeartbeats 8000000
def walkCode (H:Code 7):Code 6 := .notation (.compose (.var 3)) H H (.compose (.var 5))
def walkT {n:Nat}(H:Code 7)(y p b T a C:Term n):Term n:=.app (walkCode H) (args6 y p b T a C)
def stepT {n:Nat}(H:Code 7)(z y p b T a C:Term n):Term n:=.app H (args7 z y p b T a C)
section
variable {H : Code 7}
'''
footer='''
#print axioms walk_zero
#print axioms walk_digit
#print axioms walk_half
end
end
end G2188Walk
'''
Path('Walk.lean').write_text(header+'\n'.join(adapt(t) for t in chunks)+footer)
