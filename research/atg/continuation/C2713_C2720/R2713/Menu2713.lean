import Prediction2713
import VolumeBound2713
namespace R2713
open ATG.G2636 ATG.G2644 ATG.G2652
variable {Z X U : Type}

def menuSolve (W : Z→Bool) (M : List (PredTree Z)) (n r : Nat) : Bool :=
  M.any (fun t => tailSolve W t n r)

theorem menu_sound (W : Z→Bool) (M : List (PredTree Z)) (n r : Nat)
    (h : menuSolve W M n r=true) : ∃ w,W w=true := by
  obtain ⟨t,_,ht⟩ := List.any_eq_true.mp h
  exact tailSolve_sound W t n r ht

theorem menu_complete (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U)
    (q n r : Nat) (M : List (PredTree Z))
    (wins : ∀ h,Legal S c W h→h.length<q)
    (bounded : (∃ z,W z=true)→∃ t∈M, ∃ z,W z=true ∧
       t.erase.trace z n=reuse S c W dummy Us z q [] ∧
       (weight (t.mask z n)≤r ∨ n≤weight (t.mask z n)+r)) :
    menuSolve W M n r=true ↔ ∃ z,W z=true := by
  constructor
  · exact menu_sound W M n r
  · intro hp
    obtain ⟨t,ht,z,hz,he,hl⟩ := bounded hp
    obtain ⟨w,hw,hW⟩ := valid_reuse_finds S c W dummy Us z hz q wins
    exact List.any_eq_true.mpr ⟨t,ht,tailSolve_complete W t z w n r (he.trans hw) hW hl⟩

theorem missed_menu_errors (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (Us : List U)
    (q n r : Nat) (M : List (PredTree Z))
    (wins : ∀ h,Legal S c W h→h.length<q)
    (miss : menuSolve W M n r=false)
    (t : PredTree Z) (ht : t∈M) (z : Z) (hz : W z=true)
    (he : t.erase.trace z n=reuse S c W dummy Us z q []) :
    r<weight (t.mask z n) ∧ weight (t.mask z n)+r<n := by
  have hmiss : tailSolve W t n r=false := by
    cases hh : tailSolve W t n r with
    | false => rfl
    | true =>
      have he : menuSolve W M n r=true := List.any_eq_true.mpr ⟨t,ht,hh⟩
      rw [miss] at he
      contradiction
  exact missed_positive_errors S c W dummy Us q n r t wins z hz he hmiss

def menuCandidates : List (PredTree Z) → Nat → Nat → List (PredTree Z × List Bool)
  | [],_,_ => []
  | t::M,n,r => (tailMasks n r).map (fun mask => (t,mask)) ++ menuCandidates M n r

theorem menuCandidates_count (M : List (PredTree Z)) (n r : Nat) :
    (menuCandidates M n r).length=M.length*(2*volume n r) := by
  induction M with
  | nil => simp [menuCandidates]
  | cons t M ih =>
    simp only [menuCandidates,List.length_append,List.length_map,tails_count,ih,List.length_cons,Nat.succ_mul]
    omega

theorem menuCandidates_bound (M : List (PredTree Z)) (n r : Nat) :
    (menuCandidates M n r).length≤M.length*(2*(n+1)^r) := by
  rw [menuCandidates_count]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (volume_le n r))

#print axioms menu_sound
#print axioms menu_complete
#print axioms missed_menu_errors
#print axioms menuCandidates_count
#print axioms menuCandidates_bound
end R2713
