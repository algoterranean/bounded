import ErrorMasks2713
import Reuse2652
namespace R2713
open ATG.G2636 ATG.G2644 ATG.G2652

variable {Z X U : Type}
/-- Prediction is a known-state bit at an adaptive observation node.
It is not an extra oracle and does not change the genuine path. -/
inductive PredTree (Z : Type) where
  | leaf (answer : Option Z)
  | ask (query : Z→Bool) (pred : Bool) (no yes : PredTree Z)

def PredTree.erase : PredTree Z→QueryTree Z
  | .leaf a => .leaf a
  | .ask q _ l r => .ask q l.erase r.erase

def PredTree.walk : PredTree Z→List Bool→Option Z
  | .leaf a,_ => a
  | .ask _ _ _ _,[] => none
  | .ask _ p l r,e::es => if (if e then !p else p) then r.walk es else l.walk es

def PredTree.mask : PredTree Z→Z→Nat→List Bool
  | .leaf _,_,n => List.replicate n false
  | .ask _ _ _ _,_,0 => []
  | .ask q p l r,z,n+1 =>
      (decide (q z ≠ p)) :: (if q z then r.mask z n else l.mask z n)

theorem mask_length (t : PredTree Z) (z : Z) (n : Nat) : (t.mask z n).length=n := by
  induction t generalizing n with
  | leaf a => simp [PredTree.mask]
  | ask q p l r il ir =>
    cases n with
    | zero => rfl
    | succ n => by_cases h : q z=true <;> simp [PredTree.mask,h,il,ir]

theorem walk_mask (t : PredTree Z) (z : Z) (n : Nat) :
    t.walk (t.mask z n)=t.erase.trace z n := by
  induction t generalizing n with
  | leaf a => rfl
  | ask q p l r il ir =>
    cases n with
    | zero => rfl
    | succ n =>
      cases p <;> by_cases h : q z=true <;>
        simp [PredTree.walk,PredTree.mask,PredTree.erase,QueryTree.trace,h,il,ir]

def tailSolve (W : Z→Bool) (t : PredTree Z) (n r : Nat) : Bool :=
  (tailMasks n r).any (fun mask => (t.walk mask).any W)

theorem tailSolve_sound (W : Z→Bool) (t : PredTree Z) (n r : Nat)
    (h : tailSolve W t n r=true) : ∃ w,W w=true := by
  obtain ⟨mask,_,hm⟩ := List.any_eq_true.mp h
  cases he : t.walk mask with
  | none => simp [he] at hm
  | some w => exact ⟨w,by simpa [he] using hm⟩

theorem tailSolve_complete (W : Z→Bool) (t : PredTree Z) (z w : Z) (n r : Nat)
    (h : t.erase.trace z n=some w) (hw : W w=true)
    (hsmall : weight (t.mask z n)≤r ∨ n≤weight (t.mask z n)+r) :
    tailSolve W t n r=true := by
  apply List.any_eq_true.mpr
  refine ⟨t.mask z n,tails_cover n r _ (mask_length t z n) hsmall,?_⟩
  simp [walk_mask,h,hw]

/-- Actual G2652 interface: one genuine repeated witness whose observation
trace is correctly implemented and has a biased prediction-error mask
suffices. Incorrect guessed histories are rejected by the real verifier. -/
theorem predicted_reuse_decides (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U)
    (q n r : Nat) (t : PredTree Z)
    (wins : ∀ h,Legal S c W h→h.length<q)
    (bounded : (∃ z,W z=true)→∃ z,W z=true ∧
       t.erase.trace z n=reuse S c W dummy Us z q [] ∧
       (weight (t.mask z n)≤r ∨ n≤weight (t.mask z n)+r)) :
    tailSolve W t n r=true ↔ ∃ z,W z=true := by
  constructor
  · exact tailSolve_sound W t n r
  · intro hp
    obtain ⟨z,hz,he,hl⟩ := bounded hp
    obtain ⟨w,hw,hW⟩ := valid_reuse_finds S c W dummy Us z hz q wins
    exact tailSolve_complete W t z w n r (he.trans hw) hW hl

theorem missed_positive_errors (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U)
    (q n r : Nat) (t : PredTree Z)
    (wins : ∀ h,Legal S c W h→h.length<q) (z : Z) (hz : W z=true)
    (he : t.erase.trace z n=reuse S c W dummy Us z q [])
    (miss : tailSolve W t n r=false) :
    r<weight (t.mask z n) ∧ weight (t.mask z n)+r<n := by
  obtain ⟨w,hw,hW⟩ := valid_reuse_finds S c W dummy Us z hz q wins
  by_cases hb : weight (t.mask z n)≤r ∨ n≤weight (t.mask z n)+r
  · have hh := tailSolve_complete W t z w n r (he.trans hw) hW hb
    rw [miss] at hh
    contradiction
  · omega

#print axioms mask_length
#print axioms walk_mask
#print axioms tailSolve_sound
#print axioms tailSolve_complete
#print axioms predicted_reuse_decides
#print axioms missed_positive_errors
end R2713
