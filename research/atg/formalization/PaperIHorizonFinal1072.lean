import PaperIHorizonLiteral1072

namespace ATG.PaperIHorizonFinal1072
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.PaperIHorizonCut1072 ATG.PaperIHorizonRecords1072 ATG.PaperIHorizonCriterion1072
open ATG.PaperIHorizonCanonical1072 ATG.PaperIHorizonMarked1072 ATG.PaperIHorizonLiteral1072
open ATG.TwoSorted ATG.StandardV0 Filter
noncomputable section
set_option maxHeartbeats 1500000

def stdMark (w:Bits):stdCanonical.Str:=⟨mark w,mark_canon _⟩
theorem stdMarked (w:Bits):stdMark w≠stdMark [] ∨ (stdMark w).val≠[] :=
  Or.inr (by simp [stdMark,mark])
theorem std_mark_nonempty (w:Bits):(stdMark w).val≠[]:=by simp [stdMark,mark]

theorem std_mark_surj (w:stdCanonical.Str)(h:w.val≠[]):∃ v:Bits,stdMark v=w :=
  ⟨w.val.dropLast,Subtype.ext (mark_dropLast _ w.property h)⟩

theorem std_guard (j:Nat)(n:NEnv stdCanonical)(s:SEnv stdCanonical):
    FullFormula.Holds stdCanonical n s (guard j)↔(s j).val≠[] := by
  change (s j).val.length≠0↔_
  exact not_congr List.length_eq_zero_iff

theorem std_valid {A:Spec}(L:Literal A)(n:NEnv stdCanonical)(s:SEnv stdCanonical)
    (E:Bits)(he:s 0=stdMark E):
    Eval stdCanonical n s L.validF↔A.valid (E,n 0) := by
  rw [std_absoluteness]
  exact L.valid_exact _ _ E (congrArg Subtype.val he)

theorem std_rel {P:Pair→Bits→Bits→Bits→Prop}{p:Formula}
    (pex:∀ (n:NEnv stdModel)(s:SEnv stdModel)(E F C R:Bits),
      s 3=mark E→s 2=mark F→s 1=mark C→s 0=mark R→
      (Eval stdModel n s p↔P (E,n 0) F C R))
    (n:NEnv stdCanonical)(s:SEnv stdCanonical)(E F C R:Bits)
    (he:s 3=stdMark E)(hf:s 2=stdMark F)(hc:s 1=stdMark C)(hr:s 0=stdMark R):
    Eval stdCanonical n s p↔P (E,n 0) F C R := by
  rw [std_absoluteness]
  exact pex _ _ _ _ _ _ (congrArg Subtype.val he) (congrArg Subtype.val hf)
    (congrArg Subtype.val hc) (congrArg Subtype.val hr)

theorem std_H {A:Spec}(L:Literal A)(h:standardH A)
    (n:NEnv stdCanonical)(s:SEnv stdCanonical):FullFormula.Holds stdCanonical n s (hSentence L) := by
  simp only [hSentence,FullFormula.Holds,std_guard]
  intro E c ⟨hne,hv⟩
  obtain ⟨e,rfl⟩:=std_mark_surj E hne
  have hvalid:A.valid (e,c):=(std_valid L _ _ e rfl).mp hv
  obtain ⟨N,F,C,R,_,ht,hbad⟩:=h (e,c) hvalid
  exact ⟨stdMark F,std_mark_nonempty F,stdMark C,std_mark_nonempty C,stdMark R,std_mark_nonempty R,
    (std_rel L.trace_exact _ _ e F C R rfl rfl rfl rfl).mpr ht,
    fun h=>hbad ((std_rel L.correct_exact _ _ e F C R rfl rfl rfl rfl).mp h)⟩

def LiteralT {A:Spec}(L:Literal A):Prop :=
  ∃ b:Base, ∀ n s,FullFormula.Holds (canonical b) n s (tSentence L)
def LiteralNotH {A:Spec}(L:Literal A):Prop :=
  ∃ b:Base, ∀ n s,¬FullFormula.Holds (canonical b) n s (hSentence L)

def emptyCanonical (b:Base):CWord b :=
  ⟨ofStrings (fun _=>[]),(canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>Or.inl rfl),rn_const b 0⟩

theorem literal_T_iff {A:Spec}(L:Literal A):LiteralT L↔∃ b:Base,T b A := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,(t_literal L _ _).mp (h (fun _=>(canonical b).zero) (fun _=>emptyCanonical b))⟩
  · rintro ⟨b,h⟩
    exact ⟨b,fun n s=>(t_literal L n s).mpr h⟩

theorem literal_notH_iff {A:Spec}(L:Literal A):LiteralNotH L↔∃ b:Base,¬H b A := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,fun hh=>h (fun _=>(canonical b).zero) (fun _=>emptyCanonical b) ((h_literal L _ _).mpr hh)⟩
  · rintro ⟨b,h⟩
    exact ⟨b,fun n s hh=>h ((h_literal L n s).mp hh)⟩

/-- Exact manuscript Theorem 12.1 for the literal, bounded-checker old
language encoding, with actual TV0 cut realizations. -/
theorem literal_horizon {A:Spec}(L:Literal A)(h:standardH A):
    (LiteralT L↔LiteralNotH L) ∧ (LiteralNotH L↔¬smallError A) := by
  rw [literal_T_iff,literal_notH_iff]
  exact exact_horizon_criterion A h

theorem literal_independence {A:Spec}(L:Literal A)(h:standardH A)(hno:¬smallError A):
    ¬FullFormula.Provable ATG.MonotoneTV0.TV0Axiom (hSentence L) ∧
    ¬FullFormula.Provable ATG.MonotoneTV0.TV0Axiom (.not (hSentence L)) := by
  let b:=goodBase A h hno
  refine ⟨?_,?_⟩
  · apply FullFormula.countermodel_nonproof (canonical b) (canonical_TV0 b)
      (fun _=>(canonical b).zero) (fun _=>emptyCanonical b)
    intro hh
    exact T_not_H (goodBase_T A h hno) ((h_literal L _ _).mp hh)
  · apply FullFormula.countermodel_nonproof stdCanonical ATG.MonotoneTV0.std_satisfies_TV0
      (fun _=>stdCanonical.zero) (fun _=>stdMark [])
    exact fun hn=>hn (std_H L h _ _)

#print axioms std_H
#print axioms literal_horizon
#print axioms literal_independence
end
end ATG.PaperIHorizonFinal1072
