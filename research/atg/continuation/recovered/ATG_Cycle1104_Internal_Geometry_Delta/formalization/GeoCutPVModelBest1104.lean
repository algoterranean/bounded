import GeoCutPVModelFlip1104

/-! The actual tight neighbor-selection loop, including its cap and
monotone cost, in every indicated model. -/
namespace ATG.GeoCutPVModelBest1104
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVIteration
open ATG.GeoCutPVCost1099 ATG.GeoCutPVNeighbor1099 ATG.GeoCutPVInternalCaps1100
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareClosed1102
open ATG.GeoCutPVModelCompareLoop1101 ATG.GeoCutPVModelRecursion1101 ATG.GeoCutPVModelPowerShift1102
open ATG.GeoCutPVModelDigits1103 ATG.GeoCutPVModelForall1102 ATG.GeoCutPVModelFlip1104
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def scoreM (M:Structure)(q n a s:M.Carrier):M.Carrier:=M.func costCode ![q,n,a,s]
def bestStepM (M:Structure)(q n a s b j:M.Carrier):M.Carrier:=M.func bestStep (extend b (extend j ![q,n,a,s]))
def bestM (M:Structure)(q n a s c:M.Carrier):M.Carrier:=M.func tightNextLoop (extend c ![q,n,a,s])

theorem bestStep_modelM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s b j:M.Carrier):
    bestStepM M q n a s b j=if ltM M j n ∧ M.le (scoreM M q n a (flipM M a j s)) (scoreM M q n a b) then flipM M a j s else b:=by
  unfold bestStepM bestStep
  rw [model_compose M h,chooseT_exactM M h hi,chooseT_exactM M h hi,leT_correctM M h hi hb,leT_correctM M h hi hb,value_succM]
  have hc:value M candidateT (extend b (extend j ![q,n,a,s]))=flipM M a j s:=by
    change M.func flipCode _=_;congr 1;funext i;fin_cases i <;>rfl
  have ho:value M bestScoreT (extend b (extend j ![q,n,a,s]))=scoreM M q n a b:=by
    change M.func costCode _=_;congr 1;funext i;fin_cases i <;>rfl
  have hf:value M flipScoreT (extend b (extend j ![q,n,a,s]))=scoreM M q n a (flipM M a j s):=by
    change M.func costCode _=_;congr 1;funext i;fin_cases i
    · rfl
    · rfl
    · rfl
    · exact hc
  rw [hf,ho,hc]
  change (if (if M.le (succM M j) n then oneM M else zeroM M)=zeroM M then b else
    if (if M.le (scoreM M q n a (flipM M a j s)) (scoreM M q n a b) then oneM M else zeroM M)=zeroM M then b else flipM M a j s)=_
  by_cases hj:ltM M j n <;>by_cases he:M.le (scoreM M q n a (flipM M a j s)) (scoreM M q n a b)
  · rw [if_pos ((succ_leM M h _ _).mpr hj),if_neg (one_ne_zero M h),if_pos he,if_neg (one_ne_zero M h),if_pos ⟨hj,he⟩]
  · rw [if_pos ((succ_leM M h _ _).mpr hj),if_neg (one_ne_zero M h),if_neg he,if_pos rfl,if_neg (fun hh=>he hh.2)]
  · rw [if_neg (fun hh=>hj ((succ_leM M h _ _).mp hh)),if_pos rfl,if_neg (fun hh=>hj hh.1)]
  · rw [if_neg (fun hh=>hj ((succ_leM M h _ _).mp hh)),if_pos rfl,if_neg (fun hh=>hj hh.1)]

theorem best_capM (M:Structure)(h:AxModel M)(q n a s c:M.Carrier):M.le (bestM M q n a s c) (powM M a):=by
  have he:=model_notation_bound M h (.compose (.var 3)) (stepCode bestStep) (stepCode bestStep) (.compose (sh (.var 3) one)) (extend c ![q,n,a,s])
  rw [model_compose M h,value_shM,value_oneM] at he;exact he

theorem bestStep_capM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s b j:M.Carrier)
    (hs:M.le b (powM M a)):M.le (bestStepM M q n a s b j) (powM M a):=by
  rw [bestStep_modelM M h hi hb];split
  · exact flip_boundM M h hi hb _ _ _
  · exact hs

theorem best_zeroM (M:Structure)(h:AxModel M)(q n a s:M.Carrier)(hs:M.le s (powM M a)):
    bestM M q n a s (zeroM M)=s:=by
  unfold bestM tightNextLoop iterCode
  rw [notation_zeroM M h]
  · rw [model_compose M h];rfl
  · rw [model_compose M h,model_compose M h,value_shM,value_oneM];exact hs

theorem best_stepM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s c:M.Carrier)(hc:c≠zeroM M):
    bestM M q n a s c=bestStepM M q n a s (bestM M q n a s (mspM M c (oneM M))) (lenM M (mspM M c (oneM M))) :=by
  let y:=mspM M c (oneM M)
  have hB:=bestStep_capM M h hi hb q n a s _ (lenM M y) (best_capM M h q n a s y)
  have hstep:M.func (stepCode bestStep) (extend (bestM M q n a s y) (extend y ![q,n,a,s]))=
    bestStepM M q n a s (bestM M q n a s y) (lenM M y):=stepCode_model M h _ _ _ _
  rcases binary_cases M h c with he|ho
  · have hy:y≠zeroM M:=by intro hz;apply hc;change c=mulM M (twoM M) y at he;rw [hz,mul_zeroM M h] at he;exact he
    have hg:=notation_evenM M h (.compose (.var 3)) (stepCode bestStep) (stepCode bestStep) (.compose (sh (.var 3) one)) ![q,n,a,s] y hy
    change (M.le (M.func (stepCode bestStep) (extend (bestM M q n a s y) (extend y ![q,n,a,s]))) (M.func (.compose (sh (.var 3) one)) (extend (mulM M (twoM M) y) ![q,n,a,s]))) →
      bestM M q n a s (mulM M (twoM M) y)=M.func (stepCode bestStep) (extend (bestM M q n a s y) (extend y ![q,n,a,s])) at hg
    rw [hstep,model_compose M h,value_shM,value_oneM] at hg
    calc
      _=bestM M q n a s (mulM M (twoM M) y):=congrArg (fun u=>bestM M q n a s u) he
      _=_:=hg hB
  · have hg:=notation_oddM M h (.compose (.var 3)) (stepCode bestStep) (stepCode bestStep) (.compose (sh (.var 3) one)) ![q,n,a,s] y
    change (M.le (M.func (stepCode bestStep) (extend (bestM M q n a s y) (extend y ![q,n,a,s]))) (M.func (.compose (sh (.var 3) one)) (extend (succM M (mulM M (twoM M) y)) ![q,n,a,s]))) →
      bestM M q n a s (succM M (mulM M (twoM M) y))=M.func (stepCode bestStep) (extend (bestM M q n a s y) (extend y ![q,n,a,s])) at hg
    rw [hstep,model_compose M h,value_shM,value_oneM] at hg
    calc
      _=bestM M q n a s (succM M (mulM M (twoM M) y)):=congrArg (fun u=>bestM M q n a s u) ho
      _=_:=hg hB

theorem bestStep_nonincM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s b j:M.Carrier):
    M.le (scoreM M q n a (bestStepM M q n a s b j)) (scoreM M q n a b):=by
  rw [bestStep_modelM M h hi hb];split
  · rename_i he;exact he.2
  · exact le_reflM M h hi _

theorem bestStep_le_flipM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s b j:M.Carrier)
    (hj:ltM M j n):M.le (scoreM M q n a (bestStepM M q n a s b j)) (scoreM M q n a (flipM M a j s)):=by
  rw [bestStep_modelM M h hi hb];split
  · exact le_reflM M h hi _
  · rename_i he;exact (le_totalM M h hi _ _).resolve_right (fun hs=>he ⟨hj,hs⟩)

theorem best_seenM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s i:M.Carrier)
    (hin:ltM M i n):∀ c,ltM M i (lenM M c)→M.le (scoreM M q n a (bestM M q n a s c)) (scoreM M q n a (flipM M a i s)):=by
  let t:Term 6:=.app tightNextLoop ![.var 0,.var 2,.var 3,.var 4,.var 5]
  let f:Term 6:=.app flipCode ![.var 4,.var 1,.var 5]
  let p:Term 6:=.app costCode ![.var 2,.var 3,.var 4,t]
  let r:Term 6:=.app costCode ![.var 2,.var 3,.var 4,f]
  let F:OpenFormula 6:=.imp (.and (.le (.var 1) (len (.var 0))) (.not (.eq (.var 1) (len (.var 0))))) (.le p r)
  apply pind_model M h F (extend i ![q,n,a,s]) (fun c=>ltM M i (lenM M c)→M.le (scoreM M q n a (bestM M q n a s c)) (scoreM M q n a (flipM M a i s)))
  · intro c
    change ((M.le i (value M (len (.var 0)) (extend c (extend i ![q,n,a,s])))∧i≠value M (len (.var 0)) (extend c (extend i ![q,n,a,s])))→
      M.le (value M p (extend c (extend i ![q,n,a,s]))) (value M r (extend c (extend i ![q,n,a,s]))))↔_
    have ht:value M t (extend c (extend i ![q,n,a,s]))=bestM M q n a s c:=by
      change M.func tightNextLoop _=_;congr 1;funext j;fin_cases j <;>rfl
    have hf:value M f (extend c (extend i ![q,n,a,s]))=flipM M a i s:=by
      change M.func flipCode _=_;congr 1;funext j;fin_cases j <;>rfl
    have hp:value M p (extend c (extend i ![q,n,a,s]))=scoreM M q n a (bestM M q n a s c):=by
      change M.func costCode _=_;congr 1;funext j;fin_cases j <;>first | rfl | exact ht
    have hr:value M r (extend c (extend i ![q,n,a,s]))=scoreM M q n a (flipM M a i s):=by
      change M.func costCode _=_;congr 1;funext j;fin_cases j <;>first | rfl | exact hf
    rw [value_lenM,hp,hr];rfl
  · intro hc;rw [len_zeroM M h] at hc;exact (hc.2 (le_zero_eq M h hi _ hc.1)).elim
  · intro c ih hc'
    by_cases hc:c=zeroM M
    · subst c;rw [len_zeroM M h] at hc';exact (hc'.2 (le_zero_eq M h hi _ hc'.1)).elim
    · let y:=mspM M c (oneM M)
      have hlen:lenM M c=succM M (lenM M y):=len_stepM M h c hc
      rw [hlen] at hc'
      have hle:=lt_succ_implies_leM M h hi hb _ _ hc'
      rw [best_stepM M h hi hb q n a s c hc]
      by_cases he:i=lenM M y
      · rw [he];exact bestStep_le_flipM M h hi hb _ _ _ _ _ _ (he ▸ hin)
      · exact le_transM M h hi hb _ _ (ih ⟨hle,he⟩) _ (bestStep_nonincM M h hi hb _ _ _ _ _ _)

theorem tightNext_model_exactM (M:Structure)(h:AxModel M)(q n a s:M.Carrier):
    M.func tightNextCode ![q,n,a,s]=bestM M q n a s a:=by
  unfold tightNextCode bestM;rw [model_compose M h]
  change M.func tightNextLoop _=_;congr 1;funext j;fin_cases j <;>rfl

theorem tightNext_le_all_flipsM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s:M.Carrier)
    (hn:M.le n (lenM M a))(i:M.Carrier)(hin:ltM M i n):
    M.le (scoreM M q n a (M.func tightNextCode ![q,n,a,s])) (scoreM M q n a (flipM M a i s)):=by
  rw [tightNext_model_exactM M h];exact best_seenM M h hi hb q n a s i hin a (lt_le_transM M h hi hb hin hn)

#print axioms best_stepM
#print axioms best_seenM
#print axioms tightNext_le_all_flipsM
end
end ATG.GeoCutPVModelBest1104
