import PaperIPumpingLargerPower1075
namespace ATG.PaperIPumpingLarger1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBareLaws ATGPaperIIICNBarePow
open ATG.PaperIPumpingNumericCode1074
open ATG.PaperIPumpingModelParse1073 ATG.GuardedResourcePrograms PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def orderParams (M : Model) (t i u d N n C : M.Num) : NEnv M :=
  push t (push i (push u (push d (push N (pairEnv n C)))))

def rangeOrderFormula : Formula :=
  (imp (le (free 2) (free 0)) (all (free 5) fun v=>all (free 6) fun e=>
    imp (atF (free 7) (free 5) (add (free 1) (free 0)) v e)
      (PaperI.NativeFormula.and (le (free 3) v) (PaperI.NativeFormula.and (le e (free 4))
        (imp (lt (free 2) (free 0)) (PaperI.NativeFormula.and (lt (free 3) v) (lt e (free 4)))))))) 0

theorem order_sem (M : Model) (k t i u d N n C : M.Num) (R P : M.Str) :
    Eval M (push k (orderParams M t i u d N n C)) (pairEnv R P) rangeOrderFormula↔
    (M.le i k→∀ v e,M.le v N→M.le e n→ atRel M C N P R (M.add t k) v e→
      M.le u v∧M.le e d∧(strict M i k→strict M u v∧strict M e d)) := by
  simp only [rangeOrderFormula,orderParams,atF,atRel,SpanLen,Span,Field,spanF,fieldF,pbit,idxM,
    PaperI.NativeFormula.and,existsN,all,imp,lt,le,eq,atRow,addr,bit,free,pairE,pairT_model,numeral,evalNatTerm_generic,nv,
    add,mul,Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,row,strict]
  grind

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom)
variable {q n N h : M.Num} {P W T B R : M.Str} (H : Check M q n N P W T B)
variable (L:LargerRun M q n N h P R)
include F HV H L

theorem ordered_range {t : M.Num} (horizon:M.le (M.add t q) h)
    (hInternal:∀ i j d,M.le i q→At M q n N P R (M.add t i) j d→strict M M.one d) :
    ∀ i j u v d e,M.le j q→M.le i j→At M q n N P R (M.add t i) u d→
      At M q n N P R (M.add t j) v e→
      M.le u v∧M.le e d∧(strict M i j→strict M u v∧strict M e d) := by
  let S : SEnv M:=pairEnv R P
  intro i j u v d e hj hij hU hV
  have hI : Eval M (push j (orderParams M t i u d N n (capM M q n N))) S rangeOrderFormula := by
    apply bounded_induction F HV rangeOrderFormula (orderParams M t i u d N n (capM M q n N)) S j
    · apply (order_sem _ _ _ _ _ _ _ _ _ _ _).mpr
      intro hi w a hw ha hA
      have he:i=M.zero:=F.B7 _ _ hi (F.B9 _)
      subst i
      have hTime:M.le (M.add t M.zero) h:=by
        rw [F.B3];exact le_trans F HV S _ _ _ (F.B8 _ _) horizon
      obtain ⟨h1,h2⟩:=at_unique F HV S H L hTime hU hA
      subst w;subst a
      exact ⟨le_refl F _,le_refl F _,fun hk=>False.elim (hk.2 rfl)⟩
    · intro k hk hIH
      apply (order_sem _ _ _ _ _ _ _ _ _ _ _).mpr
      intro hi w a hw ha hA
      have hkq:=strict_le_trans F HV S _ _ _ hk hj
      have hNextQ:=suc_le_of_strict F _ _ hkq
      have hNextTime:=le_trans F HV S _ _ _ (add_le_add_left F HV S _ _ _ hNextQ) horizon
      rcases (le_suc_split F _ _).mp hi with hik|he
      · have hTk:strict M (M.add t k) h:=strict_le_trans F HV S _ _ _
          (add_strict_left F HV S _ _ t hkq) horizon
        obtain ⟨b,c,hB,hc,hcn⟩:=at_exists F HV S H L hTk.1
        have hB':strict M M.one c:=hInternal _ _ _ hkq.1 hB
        have hPrior: M.le u b∧M.le c d∧(strict M i k→strict M u b∧strict M c d):=
          (order_sem _ _ _ _ _ _ _ _ _ _ _).mp hIH hik _ _ hB.1.1 hcn hB
        rw [F.B4] at hA
        rcases at_step F HV S H L hTk hB hA with ⟨_,hEq,_⟩|⟨hBW,hAC,_,_⟩
        · exact False.elim (hB'.2 hEq.symm)
        · have huW:=le_strict_trans F HV S _ _ _ hPrior.1 hBW
          have haD:=strict_le_trans F HV S _ _ _ hAC hPrior.2.1
          exact ⟨huW.1,haD.1,fun _=>⟨huW,haD⟩⟩
      · subst i
        obtain ⟨h1,h2⟩:=at_unique F HV S H L hNextTime hU hA
        subst w;subst a
        exact ⟨le_refl F _,le_refl F _,fun hk=>False.elim (hk.2 rfl)⟩
  have hTime:=le_trans F HV S _ _ _ (add_le_add_left F HV S _ _ _ hj) horizon
  exact (order_sem _ _ _ _ _ _ _ _ _ _ _).mp hI hij _ _ hV.1.1 (at_positive F HV S H L hTime hV).2 hV

theorem internal_power_range {t cap : M.Num} (horizon:M.le (M.add t q) h)
    (hCap:Rel M cnExp (pairEnv R P) q cap) (HT:PowerTotal M (pairEnv R P))
    (hFirst:∀ j d,At M q n N P R t j d→strict M cap d) :
    ∀ i j d,M.le i q→At M q n N P R (M.add t i) j d→strict M M.one d := by
  let S : SEnv M:=pairEnv R P
  intro i j d hi hA
  obtain ⟨e,he⟩:=(le_difference F HV S _ _).mp hi
  rw [add_comm F HV S i e] at he
  obtain ⟨p,hP⟩:=HT e
  have hLt:=range_above_power F HV H L horizon hCap hFirst i j d e p hi hA he hP
  exact le_strict_trans F HV S _ _ _ (one_le_positive F HV S p ((cn_graphLaws M HV S).pos _ _ hP)) hLt

#print axioms order_sem
#print axioms ordered_range
#print axioms internal_power_range
end
end ATG.PaperIPumpingLarger1075
