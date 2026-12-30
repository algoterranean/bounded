import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
namespace D2722
open Finset
open Classical
set_option linter.unusedSectionVars false
noncomputable section
variable {C Y A : Type} [Fintype C] [Fintype Y] [DecidableEq Y]

def image (f : C → Y) : Finset Y := univ.image f

theorem image_bound (f : C → Y) : (image f).card ≤ Fintype.card C := by
  unfold image
  simpa using (Finset.card_image_le (s := (Finset.univ : Finset C)) (f := f))

-- Successful candidate verification only accepts the real image.
theorem verified_inversion_bound (f : C → Y) (inv : Y → Option C) :
    ((univ : Finset Y).filter (fun y => (inv y).map f = some y)).card ≤
      Fintype.card C := by
  classical
  apply le_trans (Finset.card_le_card (t := image f) ?_) (image_bound f)
  intro y hy
  have h := (Finset.mem_filter.mp hy).2
  cases e : inv y with
  | none => simp [e] at h
  | some c =>
      have hc : f c = y := by simpa [e] using h
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩

-- A total inverse need work only on positive inputs to give exact recognition.
theorem verified_inversion_characterization (f : C → Y) (inv : Y → Option C)
    (h : ∀ c, (inv (f c)).map f = some (f c)) (y : Y) :
    (inv y).map f = some y ↔ y ∈ image f := by
  constructor
  · intro hy
    cases e : inv y with
    | none => simp [e] at hy
    | some c =>
      have hc : f c = y := by simpa [e] using hy
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
  · intro hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
    exact h c

-- Even an untrusted external short certificate cannot pass a sound
-- range-rejection checker on a genuine generated sample.  The same
-- disjointness holds after existential enumeration of the certificates.
theorem no_sound_certificate_on_samples
    (f : C → Y) (sample : A → C) {W : Type} (accept : Y → W → Prop)
    (sound : ∀ y w, accept y w → y ∉ image f) (a : A) :
    ¬ ∃ w, accept (f (sample a)) w := by
  intro ⟨w, hw⟩
  exact sound _ _ hw (Finset.mem_image.mpr ⟨sample a, Finset.mem_univ _, rfl⟩)

-- The complement proportion bound is stated without division: at least
-- |Y|-|C| literal outputs are missed, irrespective of malformed code.
theorem omitted_count (f : C → Y) :
    Fintype.card Y - Fintype.card C ≤ ((image f)ᶜ).card := by
  classical
  rw [Finset.card_compl]
  exact Nat.sub_le_sub_left (image_bound f) _

#print axioms image_bound
#print axioms verified_inversion_bound
#print axioms verified_inversion_characterization
#print axioms no_sound_certificate_on_samples
#print axioms omitted_count
end
end D2722
