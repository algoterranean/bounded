import PaperIPumpingNumericCode1074
namespace ATG.PaperIPumpingNumericCode1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIICNBareMask ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

-- A fixed bounded step body uses free numeric registers j, prefix, then parameters.
def callRuleF (psi : Formula) (j r : E) : P := fun d=>
  subBound (fun k=>if k=0 then j d else if k=1 then r d else .var (k+d)) id psi

def codeExistsFormula (psi : Formula) : Formula :=
  (existsN (free 1) fun c=>PaperI.NativeFormula.and
    (existsN (free 1) fun p=>PaperI.NativeFormula.and (GraphAt cnExp (free 0) p) (lt c p))
    (all (free 0) fun j=>imp (lt j (free 0)) (all (free 1) fun p=>
      imp (GraphAt cnExp j p) (all (free 1) fun r=>imp (rem c p r)
        (PaperI.NativeFormula.iff (lenBit p c) (callRuleF psi j r)))))) 0

def RuleEval (M : Model) (psi : Formula) (n : NEnv M) (s : SEnv M) (j r : M.Num) : Prop :=
  Eval M (push j (push r n)) s psi

def CodeValid (M : Model) (psi : Formula) (n : NEnv M) (s : SEnv M) (i cap c : M.Num) : Prop :=
  (∃ p,M.le p cap∧Rel M cnExp s i p∧strict M c p)∧
  ∀ j p r,strict M j i→M.le p cap→M.le r cap→Rel M cnExp s j p→ RemM M c p r→
    (LenBitM M p c↔RuleEval M psi n s j r)

theorem code_exists_sem (M : Model) (psi : Formula) (n : NEnv M) (s : SEnv M) (i cap : M.Num) :
    Eval M (push i (push cap n)) s (codeExistsFormula psi)↔
      ∃ c,M.le c cap∧CodeValid M psi n s i cap c := by
  simp only [codeExistsFormula,CodeValid,PaperI.NativeFormula.and,PaperI.NativeFormula.iff,existsN,all,imp,lt,free,Eval,evalTerm,push,
    graphAt_eval,rem,qr,lenBit,eq,zero,one,numeral,add,mul,PaperI.NativeFormula.or,
    QRM,RemM,LenBitM,strict,callRuleF,eval_subBound,RuleEval]
  have henv (c j p r : M.Num) :
      subNEnv M (push r (push p (push j (push c (push i (push cap n)))))) s
        (fun k=>if k=0 then .var 2 else if k=1 then .var 0 else .var (k+4)) =
        push j (push r n) := by
    funext k
    cases k with
    | zero=>rfl
    | succ k=>cases k with
      | zero=>rfl
      | succ k=>rfl
  simp only [henv,subSEnv,Function.comp_def,id]
  grind

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem code_valid_start (psi : Formula) (n : NEnv M) (cap : M.Num)
    (hCap:M.le M.one cap) : CodeValid M psi n s M.zero cap M.zero := by
  refine ⟨⟨M.one,hCap,(cn_graphLaws M HV s).zero,one_positive F HV s⟩,?_⟩
  intro j p r hj
  exact False.elim (hj.2 (F.B7 _ _ hj.1 (F.B9 _)))

theorem code_valid_extend (psi : Formula) (n : NEnv M) {i cap c : M.Num}
    (H:CodeValid M psi n s i cap c)
    (hNext:∃ p,M.le p cap∧Rel M cnExp s (suc M i) p) :
    ∃ d,M.le d cap∧CodeValid M psi n s (suc M i) cap d := by
  obtain ⟨p,hp,hP,hC⟩:=H.1
  obtain ⟨q,hq,hQ⟩:=hNext
  have hQ':q=M.add p p := (cn_graphLaws M HV s).functional _ _ _ hQ ((cn_graphLaws M HV s).forward _ _ hP)
  by_cases hRule:RuleEval M psi n s i c
  · let d:=M.add c p
    have hdQ:strict M d q:=by rw [hQ'];exact append_current_bound F HV s hC
    refine ⟨d,le_trans F HV s _ _ _ hdQ.1 hq,⟨q,hq,hQ,hdQ⟩,?_⟩
    intro j a r hj ha hr hA hR
    have hji: M.le j i := (F.B11 _ _).mpr hj
    by_cases he:j=i
    · subst j
      have hpA: a=p:=(cn_graphLaws M HV s).functional _ _ _ hA hP
      subst a
      have hrC:=rem_unique F HV s _ _ _ _ hR (append_current_rem F HV s hC)
      subst r
      exact ⟨fun _=>hRule,fun _=>append_current_bit F HV s hC⟩
    · have hjI:strict M j i:=⟨hji,he⟩
      exact (append_earlier_bit F HV s hjI hP hA).trans
        (H.2 _ _ _ hjI ha hr hA ((append_earlier_rem F HV s hjI hP hA).mp hR))
  · have hcQ:strict M c q:=by rw [hQ'];exact no_append_bound F HV s hC
    refine ⟨c,le_trans F HV s _ _ _ hcQ.1 hq,⟨q,hq,hQ,hcQ⟩,?_⟩
    intro j a r hj ha hr hA hR
    have hji: M.le j i := (F.B11 _ _).mpr hj
    by_cases he:j=i
    · subst j
      have hpA:a=p:=(cn_graphLaws M HV s).functional _ _ _ hA hP
      subst a
      have hrC:=rem_unique F HV s _ _ _ _ hR (remainder_self F HV s hC)
      subst r
      exact ⟨fun h=>False.elim (no_append_current_bit F HV s hC h),fun h=>False.elim (hRule h)⟩
    · exact H.2 _ _ _ ⟨hji,he⟩ ha hr hA hR

theorem bounded_causal_numeric_recursion (psi : Formula) (n : NEnv M) (t : M.Num)
    (H:PowerTotal M s) : ∃ cap c,Rel M cnExp s t cap∧M.le c cap∧CodeValid M psi n s t cap c := by
  obtain ⟨cap,hCap⟩:=H t
  have hOne:=power_monotone F HV s (F.B9 t) (cn_graphLaws M HV s).zero hCap
  have hT: Eval M (push t (push cap n)) s (codeExistsFormula psi) := by
    apply bounded_induction F HV (codeExistsFormula psi) (push cap n) s t
    · exact (code_exists_sem _ _ _ _ _ _).mpr ⟨M.zero,F.B9 _,code_valid_start F HV s psi n cap hOne⟩
    · intro i hi hIH
      obtain ⟨c,hc,hC⟩:=(code_exists_sem _ _ _ _ _ _).mp hIH
      have hNext:=powers_below F HV s cnExp (cn_graphLaws M HV s) t cap hCap (suc M i) (suc_le_of_strict F _ _ hi)
      exact (code_exists_sem _ _ _ _ _ _).mpr (code_valid_extend F HV s psi n hC hNext)
  obtain ⟨c,hc,hC⟩:=(code_exists_sem _ _ _ _ _ _).mp hT
  exact ⟨cap,c,hCap,hc,hC⟩

#print axioms code_exists_sem
#print axioms code_valid_start
#print axioms code_valid_extend
#print axioms bounded_causal_numeric_recursion
end
end ATG.PaperIPumpingNumericCode1074
