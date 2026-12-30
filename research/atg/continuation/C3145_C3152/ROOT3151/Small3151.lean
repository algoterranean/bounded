import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
namespace ATG.Small3151

def atom (a i : Nat) : Bool :=
  a.testBit (i/4) && a.testBit (2 + (i/2)%2) && a.testBit (4+i%2)

def atomWord (a : Nat) : Nat :=
  (List.range 8).foldl (fun x i => if atom a i then x+2^i else x) 0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
/-- A literal 2x2x2 tensor with slices I and companion of t²+t+1;
    no two of the actual 64 vector triples sum to its bit word. -/
theorem binary_rank2_excluded :
    ((List.range 64).all (fun a => (List.range 64).all
      (fun b => (atomWord a ^^^ atomWord b) != 233))) = true := by decide

theorem binary_rank3_witness :
    atomWord 26 ^^^ atomWord 47 ^^^ atomWord 53 = 233 := by decide

abbrev F4 := ZMod 2 × ZMod 2
def fadd (x y:F4):F4 := (x.1+y.1,x.2+y.2)
def fmul (x y:F4):F4 :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)
theorem nonbinary_error (x:F4) (h:x.2=1) :
    fadd (fmul x x) x = (1,0) := by
  rcases x with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

#print axioms binary_rank2_excluded
#print axioms binary_rank3_witness
#print axioms nonbinary_error
end ATG.Small3151
