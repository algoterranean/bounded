import LiteralHenkinLogic

namespace ATG.TwoSorted
open FullFormula

theorem instN_shiftedBinder (p : FullFormula) :
    instN (subst (liftNN (fun i=>.var (i+1))) id p) (.var 0)=p := by
  unfold instN
  rw [subst_comp]
  have h : compN (push (.var 0) NTerm.var) id (liftNN (fun i=>.var (i+1)))=NTerm.var := by
    funext i
    cases i <;> rfl
  rw [h]
  exact subst_id p

theorem instS_shiftedBinder (p : FullFormula) :
    instS (subst (liftSN NTerm.var) (liftSS Nat.succ) p) 0=p := by
  unfold instS
  rw [subst_comp,ATG.GuardedResourcePrograms.liftSN_id]
  have hn : compN NTerm.var (push 0 id) NTerm.var=NTerm.var := rfl
  have hs : compS (push 0 id) (liftSS Nat.succ)=id := by
    funext i
    cases i <;> rfl
  rw [hn,hs]
  exact subst_id p

theorem allN_of_not_some_not {T : Theory} (p : FullFormula) :
    Derives T [(FullFormula.someN p.not).not] (.allN p) := by
  apply Derives.allNI
  apply Derives.classicalE
  have h : Derives T (p.not::([(FullFormula.someN p.not).not] : List FullFormula).map weakN)
      (weakN (.someN p.not)) := by
    change Derives T [p.not,weakN (FullFormula.someN p.not).not] _
    apply Derives.someNI (.var 0)
    change Derives T _ (instN (subst (liftNN (fun i=>.var (i+1))) id p.not) (.var 0))
    rw [instN_shiftedBinder]
    exact .hyp (by simp)
  exact .notE (p:=weakN (.someN p.not)) (.hyp (by simp [weakN,subst])) h

theorem allS_of_not_some_not {T : Theory} (p : FullFormula) :
    Derives T [(FullFormula.someS p.not).not] (.allS p) := by
  apply Derives.allSI
  apply Derives.classicalE
  have h : Derives T (p.not::([(FullFormula.someS p.not).not] : List FullFormula).map weakS)
      (weakS (.someS p.not)) := by
    change Derives T [p.not,weakS (FullFormula.someS p.not).not] _
    apply Derives.someSI 0
    change Derives T _ (instS (subst (liftSN NTerm.var) (liftSS Nat.succ) p.not) 0)
    rw [instS_shiftedBinder]
    exact .hyp (by simp)
  exact .notE (p:=weakS (.someS p.not)) (.hyp (by simp [weakS,subst])) h

namespace HenkinState
variable {T : Theory} (S : HenkinState T)

theorem allN_iff (p : FullFormula) : S.has (.allN p) ↔ ∀ t,S.has (instN p t) := by
  classical
  constructor
  · exact fun h t=>S.from1 h (.allNE t (.hyp (by simp)))
  · intro h
    have hn : ¬S.has (.someN p.not) := by
      intro hs
      obtain ⟨t,ht⟩:=(S.someN_iff p.not).mp hs
      exact (S.not_iff (instN p t)).mp ht (h t)
    exact S.from1 ((S.not_iff _).mpr hn) (allN_of_not_some_not p)

theorem allS_iff (p : FullFormula) : S.has (.allS p) ↔ ∀ k,S.has (instS p k) := by
  classical
  constructor
  · exact fun h k=>S.from1 h (.allSE k (.hyp (by simp)))
  · intro h
    have hn : ¬S.has (.someS p.not) := by
      intro hs
      obtain ⟨k,hk⟩:=(S.someS_iff p.not).mp hs
      exact (S.not_iff (instS p k)).mp hk (h k)
    exact S.from1 ((S.not_iff _).mpr hn) (allS_of_not_some_not p)

end HenkinState
end ATG.TwoSorted
#print axioms ATG.TwoSorted.HenkinState.allN_iff
#print axioms ATG.TwoSorted.HenkinState.allS_iff
