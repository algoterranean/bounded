import FiveRecordModel
namespace ATG.FiveBoundedRecord
open ATG.TwoSorted FullFormula
open ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.NonstandardArithmetic ATG.StandardV0 Filter
noncomputable section

theorem pair_ge_left (a b : Nat) : a ≤ pairN a b := by
  unfold pairN
  have hp : a+b≤(a+b)*(a+b+1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem pair_ge_right (a b : Nat) : b ≤ pairN a b := by
  unfold pairN
  omega

/-- The exact literal checker forces an actually stored high modulus bit
rather than merely a large separately quantified number d. -/
theorem check_stored_size {n d : Nat} {W : List Bool} (h : Check n d W) :
    2^(n+1)<W.length := by
  have hf : rawBit (pairN (addrN 2 0 d 0) 1) W := h.2.1.2.2.1
  have hl := rawBit_lt hf
  have h1 : d ≤ pairN (pairN 2 0) d := pair_ge_right _ _
  have h2 : pairN (pairN 2 0) d ≤ addrN 2 0 d 0 := pair_ge_left _ _
  have h3 : addrN 2 0 d 0 ≤ pairN (addrN 2 0 d 0) 1 := pair_ge_left _ _
  exact (check_degree_lower h).trans_lt (h1.trans (h2.trans h3) |>.trans_lt hl)

theorem formula_stored_size (n d : Nat) (W : List Bool)
    (h : Eval stdModel (env n d) (fun _=>W) Syn.check) : 2^(n+1)<W.length :=
  check_stored_size ((formula_standard n d W).mp h)

theorem FiveSentence_V0_independent :
    ¬ Provable V0.Axiom FiveSentence ∧ ¬ Provable V0.Axiom (.not FiveSentence) := by
  constructor
  · let raw := ofStrings (fun _=>[])
    have hc : CanonS raw := (canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>Or.inl rfl)
    have hp : Poly (Len raw) := std_poly 0
    let s : SEnv canonicalCut := fun _=>⟨raw,hc,hp⟩
    exact countermodel_nonproof canonicalCut canonicalCut_satisfies_V0 (fun _=>inputCut) s
      (cut_five_false _ s)
  · let n : NEnv stdCanonical := fun _=>stdCanonical.zero
    let s : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof stdCanonical std_satisfies_V0 n s
      (fun hn=>hn (std_five_sentence n s))

#print axioms pair_ge_left
#print axioms pair_ge_right
#print axioms check_stored_size
#print axioms formula_stored_size
#print axioms FiveSentence_V0_independent
end
end ATG.FiveBoundedRecord
