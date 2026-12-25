import PaperIPumpingLargerThreshold1075
namespace ATG.PaperIPumpingLarger1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073 ATGPaperIIICNBarePow
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBareLaws ATG.PaperIPumpingNumericCode1074
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def rangePowerFormula : Formula :=
  (all (free 2) fun j=>all (free 3) fun d=>all (free 5) fun e=>all (free 6) fun p=>
    imp (atF (free 4) (free 2) (add (free 1) (free 0)) j d)
      (imp (eq (add e (free 0)) (free 5)) (imp (GraphAt cnExp e p) (lt p d)))) 0

def rangeParams (M : Model) (t N n C q cap : M.Num) : NEnv M :=
  push t (push N (push n (push C (pairEnv q cap))))

theorem range_sem (M : Model) (i t N n C q cap : M.Num) (R P : M.Str) :
    Eval M (push i (rangeParams M t N n C q cap)) (pairEnv R P) rangePowerFormula↔
    ∀ j d e p,M.le j N→M.le d n→M.le e q→M.le p cap→
      atRel M C N P R (M.add t i) j d→M.add e i=q→Rel M cnExp (pairEnv R P) e p→strict M p d := by
  simp only [rangePowerFormula,rangeParams,atF,atRel,SpanLen,Span,Field,spanF,fieldF,pbit,idxM,
    PaperI.NativeFormula.and,existsN,all,imp,lt,le,eq,atRow,addr,bit,free,pairE,pairT_model,numeral,evalNatTerm_generic,nv,
    graphAt_eval,add,mul,Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,row,strict]
  grind

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom)
variable {q n N h : M.Num} {P W T B R : M.Str} (H : Check M q n N P W T B)
variable (L:LargerRun M q n N h P R)
include F HV H L

theorem first_small_above_half {t j d cap : M.Num}
    (ht:M.le t h) (hA:At M q n N P R t j d)
    (hc:strict M M.zero cap) (hn:M.le (M.add cap cap) n)
    (hMin:∀ i u a,strict M i t→At M q n N P R i u a→strict M (M.add cap cap) a) :
    strict M cap d := by
  let S : SEnv M:=pairEnv R P
  have hDouble:strict M cap (M.add cap cap):=by
    have h:=add_strict_left F HV S M.zero cap cap hc
    rw [F.B3] at h;exact h
  by_cases he:t=M.zero
  · subst t
    have hEq:=(at_unique F HV S H L ht hA (at_root F HV S H L)).2
    rw [hEq]
    exact strict_le_trans F HV S _ _ _ hDouble hn
  · obtain ⟨i,hi,hI⟩:=F.B12 t he
    have hi':strict M i t:=⟨hi,fun e=>neq_suc_self F i (e.trans hI.symm)⟩
    obtain ⟨u,a,hU,ha,han⟩:=at_exists F HV S H L (le_trans F HV S _ _ _ hi ht)
    have hAbove:=hMin _ _ _ hi' hU
    rw [←hI] at hA
    have hiH:=strict_le_trans F HV S _ _ _ hi' ht
    rcases at_step F HV S H L hiH hU hA with ⟨_,h1,_⟩|⟨_,_,hBound,_⟩
    · rw [h1] at hAbove
      have hOne:=one_le_positive F HV S cap hc
      exact False.elim (hAbove.2 (F.B7 _ _ hAbove.1 (le_trans F HV S _ _ _ hOne hDouble.1)))
    · have hLt:=strict_le_trans F HV S _ _ _ hAbove hBound
      refine ⟨?_,?_⟩
      · rcases F.B10 cap d with H|H
        · exact H
        · have hLe:=add_le_add_left F HV S d _ d H
          have hLe':=add_le_add_right F HV S d cap cap H
          exact False.elim (hLt.2 (F.B7 _ _ hLt.1 (le_trans F HV S _ _ _ hLe hLe')))
      · intro he'
        exact hLt.2 (by rw [he'])

theorem range_above_power {t cap : M.Num}
    (horizon:M.le (M.add t q) h)
    (hCap:Rel M cnExp (pairEnv R P) q cap)
    (hFirst:∀ j d,At M q n N P R t j d→strict M cap d) :
    ∀ i j d e p,M.le i q→At M q n N P R (M.add t i) j d→
      M.add e i=q→Rel M cnExp (pairEnv R P) e p→strict M p d := by
  let S : SEnv M:=pairEnv R P
  have HRange : ∀ i,M.le i q→Eval M (push i (rangeParams M t N n (capM M q n N) q cap)) S rangePowerFormula := by
    intro i hi
    apply bounded_induction F HV rangePowerFormula (rangeParams M t N n (capM M q n N) q cap) S i
    · apply (range_sem _ _ _ _ _ _ _ _ _ _).mpr
      intro j d e p hj hd he hp hA hEq hP
      rw [F.B3] at hEq hA
      subst e
      have heP := (cn_graphLaws M HV S).functional _ _ _ hP hCap
      exact heP.symm ▸ hFirst _ _ hA
    · intro k hk hIH
      apply (range_sem _ _ _ _ _ _ _ _ _ _).mpr
      intro j d e p hj hd he hp hA hEq hP
      have hK:strict M k q:=strict_le_trans F HV S _ _ _ hk hi
      have hPrev: M.add (suc M e) k=q:=by rw [suc_add F HV S,←F.B4];exact hEq
      have hE: M.le (suc M e) q:=hPrev ▸ (F.B8 _ _)
      have hP':Rel M cnExp S (suc M e) (M.add p p):=(cn_graphLaws M HV S).forward _ _ hP
      have hPcap:=power_monotone F HV S hE hP' hCap
      have hTk:strict M (M.add t k) h:=strict_le_trans F HV S _ _ _
        (add_strict_left F HV S _ _ t hK) horizon
      obtain ⟨u,a,hU,ha,han⟩:=at_exists F HV S H L hTk.1
      have hAbove := (range_sem _ _ _ _ _ _ _ _ _ _).mp hIH _ _ _ _ hU.1.1 han hE hPcap hU hPrev hP'
      rw [F.B4] at hA
      rcases at_step F HV S H L hTk hU hA with ⟨_,hOne,_⟩|⟨_,_,hBound,_⟩
      · have hpPos:strict M M.zero p:=(cn_graphLaws M HV S).pos _ _ hP
        have hp1:=one_le_positive F HV S p hpPos
        rw [hOne] at hAbove
        exact False.elim (hAbove.2 (F.B7 _ _ hAbove.1 (le_trans F HV S _ _ _ hp1 (F.B8 _ _))))
      · have hLt:=strict_le_trans F HV S _ _ _ hAbove hBound
        refine ⟨?_,?_⟩
        · rcases F.B10 p d with H|H
          · exact H
          · have hLe:=add_le_add_left F HV S d _ d H
            have hLe':=add_le_add_right F HV S d p p H
            exact False.elim (hLt.2 (F.B7 _ _ hLt.1 (le_trans F HV S _ _ _ hLe hLe')))
        · intro he';exact hLt.2 (by rw [he'])
  intro i j d e p hi hA he hP
  have hTime:=le_trans F HV S _ _ _ (add_le_add_left F HV S _ _ _ hi) horizon
  have hE: M.le e q:=he ▸ (F.B8 _ _)
  exact (range_sem _ _ _ _ _ _ _ _ _ _).mp (HRange i hi) _ _ _ _ hA.1.1
    (at_positive F HV S H L hTime hA).2 hE (power_monotone F HV S hE hP hCap) hA he hP

#print axioms range_sem
#print axioms first_small_above_half
#print axioms range_above_power
end
end ATG.PaperIPumpingLarger1075
