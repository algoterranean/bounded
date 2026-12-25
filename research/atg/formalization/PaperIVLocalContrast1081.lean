import PaperIVLocalTowerPoint1081

/-! Exact same-input comparison of the V0-provable compact descriptor and
the independent complete flat coefficient representation. -/
namespace ATG.PaperIVLocal1081
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings ATG.StandardV0
open ATG.PaperIVLocal1079
open ATG.FiveBoundedRecord (inputCut)
noncomputable section

theorem standard_descriptor_exists (n : Nat) :
    ∃ W : List Bool, SymbolicRecord n W := by
  have hh := std_satisfies_V0 _ (.compOf towerBoundTerm bitFormula)
    (fun _=>n) (fun _=>⟨[],Or.inl rfl⟩)
  obtain ⟨W,hW⟩ := (symbolic_body_standard _ _).mp hh
  exact ⟨W.val,hW⟩

theorem poly_bound_step (n : Nat) : towerBound (n+1)≤2*towerBound n := by
  have he : towerBound (n+1)+(n^4+32*n^3+335*n^2+1242*n+1173)=2*towerBound n := by
    rw [bound_polynomial,bound_polynomial]
    ring
  omega

theorem symbolic_bound_lt_flat (n : Nat) (hn : 18≤n) :
    towerBound n < 2^(n+1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction t with
  | zero=>decide
  | succ t ih=>
    have ha := poly_bound_step (18+t)
    have hb : 2*towerBound (18+t)<2*2^(18+t+1) := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by omega)
    have hc : 2 * 2^(18+t+1) = 2^(18+t+1+1) :=
      (Nat.mul_comm _ _).trans (pow_succ 2 (18+t+1)).symm
    rw [hc] at hb
    exact lt_of_le_of_lt ha hb

/-- At every stage count at least 19 blocks, the compact descriptor has
strictly fewer stored bits than every accepted flat coordinate checker
(including the weaker possibly reducible-quotient checker). -/
theorem same_standard_input_size (n : Nat) (hn : 18≤n) :
    ∃ W : List Bool, SymbolicRecord n W ∧ ∀ d X Y,
      GeoCheck n d X Y → W.length<X.length := by
  obtain ⟨W,hW⟩ := standard_descriptor_exists n
  exact ⟨W,hW,fun d X Y h=>hW.1.trans_lt ((symbolic_bound_lt_flat n hn).trans (geo_stored_size h))⟩

/-- Same actual nonstandard inputCut in the very model used for the
flat independence proof. The compact descriptor exists by the literal
V0 axiom there, whereas no complete point record is represented. -/
theorem same_cut_input_separation (n : NEnv canonicalCut) (s : SEnv canonicalCut) :
    Holds canonicalCut (push inputCut n) s (V0.comp towerBoundTerm bitFormula) ∧
      ¬ ∃ (d : canonicalCut.Num) (W P : canonicalCut.Str),
        Eval canonicalCut (fun j=>if j=0 then d else inputCut) (cutSEnv W P) Syn.check :=
  ⟨canonicalCut_satisfies_V0 _ (.compOf _ _) _ _,cut_no_geo_witness⟩

/-- True compact literal totality and false literal flat field totality in
one actual bounded arithmetic model, with no separate countermodel choice. -/
theorem same_cut_sentence_separation (n : NEnv canonicalCut) (s : SEnv canonicalCut) :
    Holds canonicalCut n s SymbolicSentence ∧ ¬ Holds canonicalCut n s FieldSentence :=
  ⟨fun _=>canonicalCut_satisfies_V0 _ (.compOf _ _) _ _,cut_field_false n s⟩

#print axioms standard_descriptor_exists
#print axioms poly_bound_step
#print axioms symbolic_bound_lt_flat
#print axioms same_standard_input_size
#print axioms same_cut_input_separation
#print axioms same_cut_sentence_separation
end
end ATG.PaperIVLocal1081
