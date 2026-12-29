import PaperIIBinarySourceInduction1071
import BinaryPVBoundedInduction

/-! The exact formula-transfer interface. All assumptions below describe
    the represented native Cook reduction and the witness decoder. In
    particular no assumption is made of the truth of a target-model
    existential. -/
set_option maxHeartbeats 1200000
namespace ATG.PaperII.IOUSStrictCook2421
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.DynamicLCC
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071 ATG.PaperII.BinarySourceTerms1071
open ATG.PaperII.BinarySourceInduction1071
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
open ATG.BinaryPVBaseAxioms
noncomputable section
abbrev Bits := PaperI.Native.Bits

/-- Query-level Cook interface, native SAT and exact formed matrix. The
    decoder has to be represented and convert each accepted witness to a
    genuine bounded binary witness on a large set. No arbitrary-coordinate
    choice is allowed. -/
structure StrictCook (U : Large Bits) (g : Nat → Routine)
    {n : Nat} (t : Term n) (p : OpenFormula (n+1))
    (r : Fin n → Bits → Nat) where
  F : Bits → Bits
  rep : Represented U g F
  complete : ∀ x,
    (∃ y : Nat, y ≤ evalTerm t (fun j => r j x) ∧
      Holds standardStructure (extend y (fun j => r j x)) (embedOpen p)) →
    ∃ a : Bits, rawV (F x) a = true
  decode : ∀ a : Bits → Bits, Represented U g a →
    ∃ y : Bits → Nat, BRep U g y ∧
      U.mem (fun x => rawV (F x) (a x) = true →
        y x ≤ evalTerm t (fun j => r j x) ∧
        Holds standardStructure (extend (y x) (fun j => r j x)) (embedOpen p))

theorem ordinary_bound_coord (U : Large Bits)(g : Nat → Routine)(C : BClosed U g)
    {n : Nat} (t : Term n) (r : Fin n → Bits → Nat) (hr : ∀ j, BRep U g (r j))
    (y : Bits → Nat) (hy : BRep U g y) :
    (model U g C).le (bqrep y hy) (value (model U g C) t (benv U g C r hr)) ↔
    U.mem (fun a => y a ≤ evalTerm t (fun j => r j a)) := by
  rw [value_coord]
  exact le_coord U g C _ _ _ _

theorem strict_coord_of_cook (U : Large Bits) (g : Nat → Routine) (C : BClosed U g)
    (ambient : ∀ F : Bits → Bits, Represented U g F →
      (HullSAT U g F ↔ U.mem (fun x => ∃ a : Bits, rawV (F x) a = true)))
    {n : Nat} (t : Term n) (p : OpenFormula (n+1))
    (cook : ∀ (r : Fin n → Bits → Nat), (∀ j, BRep U g (r j)) →
      Nonempty (StrictCook U g t p r)) :
    Coord U g C (bEmbed (.someLE t (.openF p))) := by
  intro r hr
  rw [some_sem]
  constructor
  · rintro ⟨Y,hY,h⟩
    let y := bchoose Y
    have hy := bchoose_rep Y
    rw [←bchoose_eq Y] at hY h
    have hb := (ordinary_bound_coord U g C t r hr y hy).mp hY
    change Holds (model U g C) (extend (bqrep y hy) (benv U g C r hr)) (embedOpen p) at h
    rw [←rpush_env] at h
    have hh := (open_coord_std U g C p _ _).mp h
    apply U.mono _ (U.inter hb hh)
    intro x hx
    apply (some_sem standardStructure _ _ _).mpr
    exact ⟨y x, by rw [standard_value]; exact hx.1, by simpa only [rpush_at] using hx.2⟩
  · intro h
    obtain ⟨K⟩ := cook r hr
    have hA : U.mem (fun x => ∃ a : Bits, rawV (K.F x) a = true) := by
      apply U.mono _ h
      intro x hx
      obtain ⟨y,hy,hp⟩ := (some_sem standardStructure _ _ _).mp hx
      rw [standard_value] at hy
      exact K.complete x ⟨y,hy,hp⟩
    obtain ⟨a,ha,hv⟩ := (ambient K.F K.rep).mpr hA
    obtain ⟨y,hy,hd⟩ := K.decode a ha
    have hh : U.mem (fun x => y x ≤ evalTerm t (fun j => r j x) ∧
        Holds standardStructure (extend (y x) (fun j => r j x)) (embedOpen p)) :=
      U.mono (fun _ h => h.2 h.1) (U.inter hv hd)
    refine ⟨bqrep y hy,(ordinary_bound_coord U g C t r hr y hy).mpr (U.mono (fun _ h => h.1) hh),?_⟩
    change Holds (model U g C) (extend (bqrep y hy) (benv U g C r hr)) (embedOpen p)
    rw [←rpush_env]
    apply (open_coord_std U g C p _ _).mpr
    exact U.mono (fun x h => by simpa only [rpush_at] using h.2) hh

#print axioms ordinary_bound_coord
#print axioms strict_coord_of_cook
end
end ATG.PaperII.IOUSStrictCook2421
