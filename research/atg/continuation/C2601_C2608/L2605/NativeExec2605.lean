import TwoSortedSemantics
import PRCore2605
namespace ATG.PAResearch.L2605
open ATG.TwoSorted

def lenNat (z:Nat):Nat := if z=0 then 0 else z.log2+1

def bitNat (z i:Nat):Bool := decide ((z/(2^i))%2=1)

def numEval (n s:Nat→Nat):NTerm→Nat
  | .var i=>n i
  | .zero=>0
  | .one=>1
  | .add a b=>numEval n s a+numEval n s b
  | .mul a b=>numEval n s a*numEval n s b
  | .length i=>lenNat (s i)

def formEval (n s:Nat→Nat):Formula→Bool
  | .falsum=>false
  | .truth=>true
  | .eq a b=>decide (numEval n s a=numEval n s b)
  | .strEq a b=>decide (s a=s b)
  | .le a b=>decide (numEval n s a≤numEval n s b)
  | .bit a j=>bitNat (s j) (numEval n s a)
  | .not p=> !(formEval n s p)
  | .and p q=>formEval n s p && formEval n s q
  | .or p q=>formEval n s p || formEval n s q
  | .implies p q=> !(formEval n s p) || formEval n s q
  | .allLE t p=>(List.range (numEval n s t+1)).all (fun i=>formEval (push i n) s p)
  | .someLE t p=>(List.range (numEval n s t+1)).any (fun i=>formEval (push i n) s p)


end ATG.PAResearch.L2605
