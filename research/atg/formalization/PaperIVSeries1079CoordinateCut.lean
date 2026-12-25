import PaperIVSeries1079Check
import PaperIHorizonCanonical1072

/-! Coordinate transfer into the existing genuine canonical
arithmetic-length-initial model. We prove eventual validity and
polynomial retention of numerical certificate slot counts; we DO NOT
claim a literal old-language formula for these new structured records
has been constructed in this module. -/
namespace ATG.PaperIVSeries1079
open ATG.PaperIVSeries1078 ATG.PaperIVSeries1077
open ATG.NonstandardArithmetic ATG.PaperIHorizonCut1072 Filter
noncomputable section

def ultraBase : Base where
  seq := ultraDen
  large k := (eventually_above k).mono fun i hi=>by
    have he := ultra_exp_ge_stage i
    have hq : ultraExp i < ultraDen i := Nat.lt_pow_self (by decide : 1<10)
    omega

theorem ultra_base_V0 :
    ATG.TwoSorted.FullFormula.Satisfies (ATG.PaperIHorizonCanonical1072.canonical ultraBase)
      ATG.TwoSorted.V0.Axiom :=
  ATG.PaperIHorizonCanonical1072.canonical_V0 ultraBase

theorem ultra_base_TV0 :
    ATG.TwoSorted.FullFormula.Satisfies (ATG.PaperIHorizonCanonical1072.canonical ultraBase)
      ATG.MonotoneTV0.TV0Axiom :=
  ATG.PaperIHorizonCanonical1072.canonical_TV0 ultraBase

/-- For every sequence of numerical indices whose binary lengths are
retained, the actual two complete coordinate certificates agree
eventually in the genuine ultra base. No numeric unary representative
of that potentially huge index is assumed. -/
theorem coordinate_binary_records (n : Nat→Nat)
    (hn : RN ultraBase (fun i=>Nat.size (n i))) :
    ∀ᶠ i in (U:Filter Nat),
      TraceLog (n i) 1 10 (checkerBit (n i)) (checkerWitness (n i)) ∧
      ValidStationary (ultraNum i) (ultraDen i) (n i) (checkerBit (n i):F₂)
        (shiftMatrix (ultraDen i) (shiftRecord (ultraDen i) (n i)).value)
        (matrixWitness (ultraDen i) (n i)) := by
  obtain ⟨k,hk⟩ := (rn_iff ultraBase _).mp hn
  exact (hk.and (eventually_above k)).mono fun i hi=>by
    have hsize : Nat.size (n i)≤ultraDen i^k := hi.1
    have hn' : n i≤2^(ultraDen i^k) := Nat.le_of_lt (Nat.size_le.mp hsize)
    have hh := binary_model_ready i k (n i) (Nat.le_of_lt hi.2) hn'
    exact ⟨hh.1,hh.2.1⟩

theorem size_succ_le_succ_size (n : Nat) : Nat.size (n+1)≤Nat.size n+1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have h := Nat.lt_size_self n
  omega

/-- All explicit finite certificate row and dense entry counts stay
retained, even though the binary index value itself need not. -/
theorem coordinate_counts_retained (n : Nat→Nat)
    (hn : RN ultraBase (fun i=>Nat.size (n i))) :
    RN ultraBase (fun i=>literalCodeSlots (literalCycle (ultraNum i) (ultraDen i))) ∧
    RN ultraBase (fun i=>((checkerWitness (n i)).map stagePowerCount).sum) ∧
    RN ultraBase (fun i=>((matrixWitness (ultraDen i) (n i)).map matrixRowSlots).sum) := by
  have hq : RN ultraBase ultraDen := rn_base ultraBase
  have hns : RN ultraBase (fun i=>Nat.size (n i+1)) :=
    rn_mono (rn_add hn (rn_const ultraBase 1)) (Filter.Eventually.of_forall fun i=>size_succ_le_succ_size _)
  have hcode : RN ultraBase (fun i=>ultraDen i^2+2*ultraDen i) :=
    rn_add (rn_pow hq 2) (rn_mul (rn_const ultraBase 2) hq)
  have href : RN ultraBase (fun i=>(Nat.size (n i+1)+2)*(6*Nat.size (n i+1)+14)) :=
    rn_mul (rn_add hns (rn_const ultraBase 2))
      (rn_add (rn_mul (rn_const ultraBase 6) hns) (rn_const ultraBase 14))
  have hmat : RN ultraBase (fun i=>(Nat.size (n i)+1)*(3*ultraDen i^2)) :=
    rn_mul (rn_add hn (rn_const ultraBase 1)) (rn_mul (rn_const ultraBase 3) (rn_pow hq 2))
  exact ⟨rn_mono hcode (Filter.Eventually.of_forall fun i=>le_of_eq (literalCycle_slots _ _)),
    rn_mono href (Filter.Eventually.of_forall fun i=>checker_total_power_rows _),
    rn_mono hmat (Filter.Eventually.of_forall fun i=>matrixWitness_slots _ _)⟩

end
end ATG.PaperIVSeries1079
