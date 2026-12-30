import Affine3102
namespace A3102
open RankBoundary3036

/-- Literal paid binary matrix columns. High input bits are ignored
    beyond column count, preserving linearity globally. -/
def columnEval : List Nat → Nat → Nat
  | [], _ => 0
  | c::cs,x => (if x.testBit 0 then c else 0) ^^^ columnEval cs (x >>> 1)

theorem columnEval_zero (cs : List Nat) : columnEval cs 0 = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [columnEval,ih]

theorem columnEval_xor (cs : List Nat) (x y : Nat) :
    columnEval cs (x ^^^ y) = columnEval cs x ^^^ columnEval cs y := by
  induction cs generalizing x y with
  | nil => simp [columnEval]
  | cons c cs ih =>
    simp only [columnEval,Nat.testBit_xor,Nat.shiftRight_xor_distrib,ih]
    cases hx : x.testBit 0 <;> cases hy : y.testBit 0 <;>
      simp [hx,hy]
    · rw [←Nat.xor_assoc,Nat.xor_comm c _,Nat.xor_assoc]
    · rw [Nat.xor_assoc]
    · rw [Nat.xor_assoc, ←Nat.xor_assoc (columnEval cs (x >>> 1)) c _,
        Nat.xor_comm (columnEval cs (x >>> 1)) c, Nat.xor_assoc c (columnEval cs (x >>> 1)) _,
        ←Nat.xor_assoc c c _,Nat.xor_self,Nat.zero_xor]

/-- A literal matrix update with origin and basis image certificate
    preserves the exact affine output set. Matrix need not come from a
    pre-fixed finite family; gate/source grammar pays all columns. -/
theorem matrix_update_preserves (off : Nat) (bs cs : List Nat) (k x : Nat)
    (hgen : ∀ b∈bs,columnEval cs b∈span bs)
    (hoff : InCoset off bs (columnEval cs off ^^^ k))
    (hx : InCoset off bs x) :
    InCoset off bs (columnEval cs x ^^^ k) :=
  affine_map_preserves off bs (columnEval cs) k (columnEval_zero cs)
    (columnEval_xor cs) hgen hoff x hx

#print axioms columnEval_zero
#print axioms columnEval_xor
#print axioms matrix_update_preserves
end A3102
