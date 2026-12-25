import PaperIVLocal1079Witness

namespace ATG.PaperIVLocal1079
open ATG.TwoSorted FullFormula
open ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.NonstandardArithmetic ATG.PowerGrammarHorizon ATG.StandardV0 Filter
open ATG.FiveBoundedRecord (env inputCut)
noncomputable section

/-- Actual old-language sentence with unary stage count and degree, and two
genuine finite coefficient-table strings. No unbounded exponent term. -/
def GeoSentence : FullFormula := .allN (.someN (.someS (.someS (.bounded Syn.check))))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem geo_check_scope : formulaScoped 2 2 Syn.check := by
  simp [Syn.check,Syn.pfull,Syn.copies,Syn.pivots,Syn.steps,Syn.localStep,
    Syn.Y,Syn.VX,Syn.VY,Syn.pmark,
    ATG.FiveBoundedRecord.Syn.full,ATG.FiveBoundedRecord.Syn.shape,
    ATG.FiveBoundedRecord.Syn.terminal,ATG.FiveBoundedRecord.Syn.sameMod,
    ATG.FiveBoundedRecord.Syn.R,ATG.FiveBoundedRecord.Syn.Q,
    ATG.FiveBoundedRecord.Syn.F,ATG.FiveBoundedRecord.Syn.A,
    ATG.FiveBoundedRecord.Syn.mark,ATG.FiveBoundedRecord.Syn.addr,
    ATG.FiveBoundedRecord.Syn.N,ATG.FiveBoundedRecord.Syn.DD,ATG.FiveBoundedRecord.Syn.D,
    PaperI.NativeFormula.and,PaperI.NativeFormula.all,PaperI.NativeFormula.existsN,
    PaperI.NativeFormula.iff,PaperI.NativeFormula.imp,PaperI.NativeFormula.lt,
    PaperI.NativeFormula.le,PaperI.NativeFormula.eq,PaperI.NativeFormula.free,
    PaperI.NativeFormula.succ,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,
    PaperI.NativeFormula.zero,PaperI.NativeFormula.one,PaperI.NativeFormula.numeral,
    PaperI.NativeFormula.natTerm,formulaScoped,termScoped,pairT]

theorem std_geo_sentence (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s GeoSentence := by
  intro a
  obtain ⟨d,W,P,h⟩ := geo_standard_witness a
  let X : stdCanonical.Str := ⟨trim W,trim_canon W⟩
  let Y : stdCanonical.Str := ⟨trim P,trim_canon P⟩
  have hx := (geo_trim a d W P).mpr h
  have he := (geo_formula_standard a d (trim W) (trim P)).mpr hx
  refine ⟨d,Y,X,?_⟩
  apply (std_absoluteness Syn.check _ _).mpr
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

def cutSEnv (W P : canonicalCut.Str) : SEnv canonicalCut := fun j=>if j=0 then W else P

theorem cut_no_geo_witness :
    ¬ ∃ (d : canonicalCut.Num) (W P : canonicalCut.Str),
      Eval canonicalCut (fun j=>if j=0 then d else inputCut) (cutSEnv W P) Syn.check := by
  rintro ⟨d,W,P,h⟩
  obtain ⟨f,hf⟩ := exists_seq d.val
  obtain ⟨g,hg⟩ := Quotient.exists_rep W.val
  obtain ⟨k,hk⟩ := Quotient.exists_rep P.val
  let nr : NR := fun j i=>if j=0 then f i else depth i
  let sr : SR := fun j=>if j=0 then g else k
  have hn : Nrep nr = canonicalInclusion.nImage (fun j=>if j=0 then d else inputCut) := by
    funext j
    by_cases hj : j=0 <;> simp [Nrep,nr,InitialEmbedding.nImage,canonicalInclusion,hj,hf,inputCut]
  have hs : Srep sr = canonicalInclusion.sImage (cutSEnv W P) := by
    funext j
    by_cases hj : j=0
    · simpa [Srep,sr,cutSEnv,InitialEmbedding.sImage,canonicalInclusion,hj] using hg
    · simpa [Srep,sr,cutSEnv,InitialEmbedding.sImage,canonicalInclusion,hj] using hk
  have hh := (canonical_absoluteness Syn.check _ _).mp h
  rw [←hn,←hs,bounded_los] at hh
  have hl : ∀ᶠ i in (U : Filter Nat), 2^(depth i+1)≤f i :=
    hh.mono fun i hi=>geo_degree_lower ((geo_formula_standard (depth i) (f i) (g i) (k i)).mp (by
      change Eval stdModel (env (depth i) (f i)) (geoSEnv (g i) (k i)) Syn.check at hi
      exact hi))
  obtain ⟨c,hc⟩ := d.property
  have hu : ∀ᶠ i in (U : Filter Nat), f i≤(i+2)^c :=
    (leM_seq _ _).mp (hf ▸ hc)
  exact Filter.eventually_const.mp (((hl.and hu).and (polynomial_below_grammar_horizon c)).mono fun i hi=>by omega)

theorem cut_geo_false (n : NEnv canonicalCut) (s : SEnv canonicalCut) :
    ¬ Holds canonicalCut n s GeoSentence := by
  intro h
  obtain ⟨d,P,W,hw⟩ := h inputCut
  apply cut_no_geo_witness
  refine ⟨d,W,P,?_⟩
  apply (formula_local Syn.check geo_check_scope
    (n:=push d (push inputCut n)) (n':=fun j=>if j=0 then d else inputCut)
    (s:=push W (push P s)) (s':=cutSEnv W P) ?_ ?_).mp hw
  · intro i hi
    cases i with
    | zero => rfl
    | succ i => cases i with | zero => rfl | succ i => omega
  · intro i hi
    cases i with
    | zero => rfl
    | succ i => cases i with | zero => rfl | succ i => omega

theorem GeoSentence_TV0_independent :
    ¬ Provable TV0Axiom GeoSentence ∧ ¬ Provable TV0Axiom (.not GeoSentence) := by
  constructor
  · let raw := ofStrings (fun _=>[])
    have hc : CanonS raw := (canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>Or.inl rfl)
    have hp : Poly (Len raw) := std_poly 0
    let s : SEnv canonicalCut := fun _=>⟨raw,hc,hp⟩
    exact countermodel_nonproof canonicalCut cut_satisfies_TV0 (fun _=>inputCut) s (cut_geo_false _ s)
  · let n : NEnv stdCanonical := fun _=>stdCanonical.zero
    let s : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof stdCanonical std_satisfies_TV0 n s (fun hn=>hn (std_geo_sentence n s))

theorem GeoSentence_V0_independent :
    ¬ Provable V0.Axiom GeoSentence ∧ ¬ Provable V0.Axiom (.not GeoSentence) := by
  constructor
  · let raw := ofStrings (fun _=>[])
    have hc : CanonS raw := (canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>Or.inl rfl)
    have hp : Poly (Len raw) := std_poly 0
    let s : SEnv canonicalCut := fun _=>⟨raw,hc,hp⟩
    exact countermodel_nonproof canonicalCut canonicalCut_satisfies_V0 (fun _=>inputCut) s (cut_geo_false _ s)
  · let n : NEnv stdCanonical := fun _=>stdCanonical.zero
    let s : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof stdCanonical std_satisfies_V0 n s (fun hn=>hn (std_geo_sentence n s))

#print axioms geo_check_scope
#print axioms std_geo_sentence
#print axioms cut_no_geo_witness
#print axioms cut_geo_false
#print axioms GeoSentence_TV0_independent
#print axioms GeoSentence_V0_independent
end
end ATG.PaperIVLocal1079
