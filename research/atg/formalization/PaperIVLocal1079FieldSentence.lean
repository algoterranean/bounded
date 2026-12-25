import PaperIVLocal1079Factor

namespace ATG.PaperIVLocal1079
open ATG.TwoSorted FullFormula
open ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.NonstandardArithmetic ATG.PowerGrammarHorizon ATG.StandardV0 Filter
open ATG.FiveBoundedRecord (env inputCut)
noncomputable section

/-- Strengthen actual GeoCheck by universal absence of any actual
coefficient factorization certificate into two positive-degree factors.
This is a literal old-language formulation, not a trusted field flag. -/
def FieldSentence : FullFormula :=
  .allN (.someN (.someS (.someS
    (.and (.bounded Syn.check) (.allS (.not (.bounded FactorSyn.check)))))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem factor_scope : formulaScoped 2 2 FactorSyn.check := by
  simp [FactorSyn.check,FactorSyn.positive,FactorSyn.shape,FactorSyn.steps,FactorSyn.loc,FactorSyn.target,
    ATG.FiveBoundedRecord.Syn.full,ATG.FiveBoundedRecord.Syn.sameMod,
    ATG.FiveBoundedRecord.Syn.R,ATG.FiveBoundedRecord.Syn.Q,
    ATG.FiveBoundedRecord.Syn.A,ATG.FiveBoundedRecord.Syn.mark,ATG.FiveBoundedRecord.Syn.addr,
    ATG.FiveBoundedRecord.Syn.N,ATG.FiveBoundedRecord.Syn.DD,ATG.FiveBoundedRecord.Syn.D,
    PaperI.NativeFormula.and,PaperI.NativeFormula.all,PaperI.NativeFormula.existsN,
    PaperI.NativeFormula.iff,PaperI.NativeFormula.imp,PaperI.NativeFormula.lt,
    PaperI.NativeFormula.eq,PaperI.NativeFormula.free,
    PaperI.NativeFormula.succ,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,
    PaperI.NativeFormula.zero,PaperI.NativeFormula.one,PaperI.NativeFormula.numeral,
    PaperI.NativeFormula.natTerm,formulaScoped,termScoped,pairT]

theorem factor_trim (n d : Nat) (W Z : List Bool) :
    FactorCheck n d (trim W) Z ↔ FactorCheck n d W Z := by
  simp only [FactorCheck,FactorSteps,ATG.FiveBoundedRecord.F,ATG.FiveBoundedRecord.Cell,trim_bit]

theorem std_field_sentence (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s FieldSentence := by
  intro a
  change Nat at a
  let d := 2^(a+1)
  let W := standardW a
  let P := pointWord a d W
  let X : stdCanonical.Str := ⟨trim W,trim_canon W⟩
  let Y : stdCanonical.Str := ⟨trim P,trim_canon P⟩
  have hh := standard_genuine_flat_point a
  have hx := (geo_trim a d W P).mpr hh.1
  have he := (geo_formula_standard a d (trim W) (trim P)).mpr hx
  refine ⟨d,Y,X,?_ ,?_⟩
  · apply (std_absoluteness Syn.check _ _).mpr
    apply (formula_local Syn.check geo_check_scope
      (n:=env a d) (n':=stdInclusion.nImage (push d (push a n)))
      (s:=geoSEnv (trim W) (trim P)) (s':=stdInclusion.sImage (push X (push Y s))) ?_ ?_).mp he
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => cases i with | zero => rfl | succ i => omega
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => cases i with | zero => rfl | succ i => omega
  · intro Z hz
    have hz' := (std_absoluteness FactorSyn.check _ _).mp hz
    have hr := (formula_local FactorSyn.check factor_scope
      (n:=stdInclusion.nImage (push d (push a n))) (n':=env a d)
      (s:=stdInclusion.sImage (push Z (push X (push Y s)))) (s':=geoSEnv Z.val (trim W)) ?_ ?_).mp hz'
    · have hf := (factor_formula_standard a d (trim W) Z.val).mp hr
      exact genuine_has_no_factor hh.1 hh.2 ((factor_trim a d W Z.val).mp hf)
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => cases i with | zero => rfl | succ i => omega
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => cases i with | zero => rfl | succ i => omega

theorem field_implies_geo (M : Model) (n : NEnv M) (s : SEnv M)
    (h : Holds M n s FieldSentence) : Holds M n s GeoSentence := by
  intro a
  obtain ⟨d,P,W,hgeo,_⟩ := h a
  exact ⟨d,P,W,hgeo⟩

theorem cut_field_false (n : NEnv canonicalCut) (s : SEnv canonicalCut) :
    ¬ Holds canonicalCut n s FieldSentence :=
  fun h=>cut_geo_false n s (field_implies_geo _ _ _ h)

theorem FieldSentence_TV0_independent :
    ¬ Provable TV0Axiom FieldSentence ∧ ¬ Provable TV0Axiom (.not FieldSentence) := by
  constructor
  · let raw := ofStrings (fun _=>[])
    have hc : CanonS raw := (canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>Or.inl rfl)
    have hp : Poly (Len raw) := std_poly 0
    let s : SEnv canonicalCut := fun _=>⟨raw,hc,hp⟩
    exact countermodel_nonproof canonicalCut cut_satisfies_TV0 (fun _=>inputCut) s (cut_field_false _ s)
  · let n : NEnv stdCanonical := fun _=>stdCanonical.zero
    let s : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof stdCanonical std_satisfies_TV0 n s (fun hn=>hn (std_field_sentence n s))

theorem FieldSentence_V0_independent :
    ¬ Provable V0.Axiom FieldSentence ∧ ¬ Provable V0.Axiom (.not FieldSentence) := by
  constructor
  · let raw := ofStrings (fun _=>[])
    have hc : CanonS raw := (canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>Or.inl rfl)
    have hp : Poly (Len raw) := std_poly 0
    let s : SEnv canonicalCut := fun _=>⟨raw,hc,hp⟩
    exact countermodel_nonproof canonicalCut canonicalCut_satisfies_V0 (fun _=>inputCut) s (cut_field_false _ s)
  · let n : NEnv stdCanonical := fun _=>stdCanonical.zero
    let s : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof stdCanonical std_satisfies_V0 n s (fun hn=>hn (std_field_sentence n s))

#print axioms factor_scope
#print axioms factor_trim
#print axioms std_field_sentence
#print axioms field_implies_geo
#print axioms cut_field_false
#print axioms FieldSentence_TV0_independent
#print axioms FieldSentence_V0_independent
end
end ATG.PaperIVLocal1079
