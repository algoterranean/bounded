import Std

set_option autoImplicit false
namespace Geometry1220

abbrev Word := List Bool

def bit (w : Word) (i : Nat) : Bool := (w[i]?).getD false

def restrict (S : List Word) (i : Nat) (b : Bool) : List Word :=
  S.filter (fun w => bit w i == b)

theorem restrict_mem {S : List Word} {i : Nat} {b : Bool} {w : Word} :
    w ∈ restrict S i b ↔ w ∈ S ∧ bit w i = b := by
  simp [restrict]

theorem restrict_subset {S : List Word} {i : Nat} {b : Bool} {w : Word}
    (h : w ∈ restrict S i b) : w ∈ S := (restrict_mem.mp h).1

theorem opposite_not_mem {S : List Word} {i : Nat} {b : Bool} {w : Word}
    (h : bit w i = !b) : w ∉ restrict S i b := by
  intro hw
  have hh := (restrict_mem.mp hw).2
  cases b <;> simp_all

theorem split_length (S : List Word) (i : Nat) :
    (restrict S i false).length + (restrict S i true).length = S.length := by
  induction S with
  | nil => simp [restrict]
  | cons w S ih =>
    cases hb : bit w i <;> simp [restrict, hb] at ih ⊢ <;> omega

theorem either_strict_of_both {S : List Word} {i : Nat}
    (h0 : 0 < (restrict S i false).length)
    (h1 : 0 < (restrict S i true).length) :
    (restrict S i false).length < S.length ∧
    (restrict S i true).length < S.length := by
  have h := split_length S i
  omega

-- A genuine negative reply cannot be overturned by a candidate in a covered
-- prefix, regardless of its precise form or the origin of its trace.
theorem no_reversal_of_empty_cover
    {F W H : Type} (Val : F → W → Prop)
    (ValidPrefix : H → Prop) (Candidate : H → F → W → Prop)
    (Cover : F → W → Prop)
    (hcov : ∀ h f w, ValidPrefix h → Candidate h f w → Val f w → Cover f w)
    {h : H} {f : F} {w : W}
    (hp : ValidPrefix h) (hc : Candidate h f w)
    (hempty : ¬ ∃ a, Cover f a) : ¬ Val f w := by
  intro hv
  exact hempty ⟨w, hcov h f w hp hc hv⟩

theorem positive_from_sound_cover
    {F W : Type} (Val Cover : F → W → Prop)
    (hsound : ∀ f w, Cover f w → Val f w)
    {f : F} {w : W} (h : Cover f w) : Val f w := hsound f w h

end Geometry1220
