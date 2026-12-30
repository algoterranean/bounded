namespace D2034Controls
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms D2034

def expected (b S : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => min S (b*expected b S i)

def cases : List (Nat × Nat × Nat) :=
  (List.range 13).flatMap fun clock => (List.range 7).flatMap fun b =>
    ([1,2,3,4,7,11,29] : List Nat).map fun S => (clock,b,S)

def smallOK : Bool := cases.all fun (clock,b,S) =>
  evalCode paidCode ![clock,b,S] == expected b S clock.size

#eval (cases.length,smallOK)
#eval (evalCode paidCode ![511,3,999], expected 3 999 9)
#eval ((evalTerm (scaleClock 28 (.var 0 : Term 1)) (fun _=>15)).size,
       (evalTerm (scaleClock 28 (.var 0 : Term 1)) (fun _=>0)).size)
def legalDegree (d : Nat) := 2^(d+1)-1
#eval (List.range 50).all (fun j => let d:=j+1; evalCode degreeCode (fun _=>legalDegree d)==legalDegree (28*d+40))
#eval ((evalCode degreeCode (fun _=>legalDegree 1)).size,(evalCode degreeCode (fun _=>legalDegree 50)).size)
end D2034Controls
