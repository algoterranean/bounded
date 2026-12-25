import PaperISparseReferenceEquiv1075

/-! Exact manuscript marked-input and c≥1 guards. The prior literal
combined record already contains the marker/length tests; this file
shows their explicit duplication and the usual c≥1 spelling are
provably immaterial in V0, not merely standard-equivalent. -/
namespace PaperI.SparseMarkedEquiv1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.SparseSyntax1074 PaperI.SparseClosure1074
open PaperI.SparseRecord1074 PaperI.SparseLiteralReference1075 PaperI.SparseReferenceEquiv1075
open ATGPaperIIIV0Arith
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem one_le_iff (M:Model)(HV:Satisfies M V0.Axiom)(σ:SEnv M)(c:M.Num):
    M.le M.one c↔c≠M.zero:=by
  let BF:=basic_facts M HV σ
  have h0:suc M M.zero=M.one:=zero_add BF HV σ _
  constructor
  · intro h he
    rw [he,←h0] at h
    exact not_suc_le_self BF _ h
  · intro h
    rw [←h0]
    exact suc_le_of_strict BF _ _ ⟨BF.B9 _,Ne.symm h⟩

theorem record_guard_any (M:Model)(HV:Satisfies M V0.Axiom)(q b n t:M.Num)(E Z F:M.Str)
    (h:ValidRecord M q b n t E Z F):Guard M F:=by
  have hm:M.length F=M.add n M.one∧M.bit n F:=by
    rcases h with h|h
    · exact ⟨h.2.1,h.2.2.1⟩
    · exact ⟨h.2.1,h.2.2.1⟩
  let BF:=basic_facts M HV (fun _=>F)
  exact ⟨n,hm.1.symm ▸ BF.B8 n M.one,hm.1,hm.2⟩

theorem failure_guard_any (M:Model)(HV:Satisfies M V0.Axiom)(s a:Nat)(E F R:M.Str)(c:M.Num)
    (h:Failure M s a E F R c):Guard M F:=by
  obtain ⟨q,b,r,w,n,Z,W,hZ,hW,hR,hf⟩:=h
  exact record_guard_any M HV _ _ _ _ _ _ _ hZ

def markedH (s a:Nat)(R:Bits):FullFormula:=
  .someS (.and (.bounded (literalWord R))
    (.allS (.allN (.implies (.bounded (.le .one (.var 0)))
      (.someS (.and (.bounded markedGuard)
        (.someS (.someS (someNum 7 (.bounded (subBound outerN outerS (failMatrix s a))))))))))))

def markedT (s a:Nat)(R:Bits):FullFormula:=
  .someS (.and (.bounded (literalWord R))
    (.someS (.someN (.and (.bounded (.le .one (.var 0)))
      (.allS (.implies (.bounded markedGuard)
        (.someS (.someS (someNum 7 (.bounded (subBound outerN outerS (totalMatrix s a))))))))))))

theorem markedH_sem (M:Model)(s a:Nat)(R:Bits)(ν:NEnv M)(σ:SEnv M):
    Holds M ν σ (markedH s a R)↔
      ∃ ref:M.Str,Lit M ref R∧∀ E:M.Str,∀ c:M.Num,M.le M.one c→
        ∃ F:M.Str,Guard M F∧Failure M s a E F ref c:=by
  change (∃ ref:M.Str,Eval M ν (push ref σ) (literalWord R)∧
    ∀ E:M.Str,∀ c:M.Num,M.le M.one c→∃ F:M.Str,
      Eval M (push c ν) (push F (push E (push ref σ))) markedGuard∧
      ∃ Z W:M.Str,∃ u t n w r b q:M.Num,
      Eval M (bindN M q b r w n t u c ν) (bindS M E Z F ref W σ) (subBound outerN outerS (failMatrix s a)))↔_
  simp only [failure_bind,guard_eval,push]
  constructor <;>rintro ⟨ref,hR,h⟩
  · exact ⟨ref,(lit_env M R ν (fun _=>M.zero) (push ref σ) (fun _=>ref) rfl).mp hR,h⟩
  · exact ⟨ref,(lit_env M R ν (fun _=>M.zero) (push ref σ) (fun _=>ref) rfl).mpr hR,h⟩

theorem markedT_sem (M:Model)(s a:Nat)(R:Bits)(ν:NEnv M)(σ:SEnv M):
    Holds M ν σ (markedT s a R)↔
      ∃ ref:M.Str,Lit M ref R∧∃ E:M.Str,∃ c:M.Num,M.le M.one c∧∀ F:M.Str,Guard M F→Success M s a E F ref c:=by
  change (∃ ref:M.Str,Eval M ν (push ref σ) (literalWord R)∧
    ∃ E:M.Str,∃ c:M.Num,M.le M.one c∧∀ F:M.Str, Eval M (push c ν) (push F (push E (push ref σ))) markedGuard→
      ∃ Z W:M.Str,∃ u t n w r b q:M.Num,
      Eval M (bindN M q b r w n t u c ν) (bindS M E Z F ref W σ) (subBound outerN outerS (totalMatrix s a)))↔_
  simp only [success_bind,guard_eval,push]
  constructor <;>rintro ⟨ref,hR,h⟩
  · exact ⟨ref,(lit_env M R ν (fun _=>M.zero) (push ref σ) (fun _=>ref) rfl).mp hR,h⟩
  · exact ⟨ref,(lit_env M R ν (fun _=>M.zero) (push ref σ) (fun _=>ref) rfl).mpr hR,h⟩

theorem marked_H_model (M:Model)(HV:Satisfies M V0.Axiom)(s a:Nat)(R:Bits)(ν:NEnv M)(σ:SEnv M):
    Holds M ν σ (H s a R)↔Holds M ν σ (markedH s a R):=by
  rw [H_sem,markedH_sem]
  constructor <;>rintro ⟨ref,hr,h⟩
  · refine ⟨ref,hr,?_⟩
    intro E c hc
    obtain ⟨F,hF⟩:=h E c ((one_le_iff M HV σ c).mp hc)
    exact ⟨F,failure_guard_any M HV _ _ _ _ _ _ hF,hF⟩
  · refine ⟨ref,hr,?_⟩
    intro E c hc
    obtain ⟨F,_,hf⟩:=h E c ((one_le_iff M HV σ c).mpr hc)
    exact ⟨F,hf⟩

theorem marked_T_model (M:Model)(HV:Satisfies M V0.Axiom)(s a:Nat)(R:Bits)(ν:NEnv M)(σ:SEnv M):
    Holds M ν σ (T s a R)↔Holds M ν σ (markedT s a R):=by
  rw [T_sem,markedT_sem]
  constructor <;>rintro ⟨ref,hr,E,c,hc,h⟩
  · exact ⟨ref,hr,E,c,(one_le_iff M HV σ c).mpr hc,h⟩
  · exact ⟨ref,hr,E,c,(one_le_iff M HV σ c).mp hc,h⟩

theorem marked_H_equivalence (s a:Nat)(R:Bits):
    Provable V0.Axiom (iffF (H s a R) (markedH s a R)):=by
  apply (literal_complete _ _).mpr
  intro M HM ν σ
  have h:=marked_H_model M HM s a R ν σ
  exact ⟨h.mp,h.mpr⟩

theorem marked_T_equivalence (s a:Nat)(R:Bits):
    Provable V0.Axiom (iffF (T s a R) (markedT s a R)):=by
  apply (literal_complete _ _).mpr
  intro M HM ν σ
  have h:=marked_T_model M HM s a R ν σ
  exact ⟨h.mp,h.mpr⟩

#print axioms one_le_iff
#print axioms record_guard_any
#print axioms failure_guard_any
#print axioms markedH_sem
#print axioms markedT_sem
#print axioms marked_H_model
#print axioms marked_T_model
#print axioms marked_H_equivalence
#print axioms marked_T_equivalence
end
end PaperI.SparseMarkedEquiv1075
