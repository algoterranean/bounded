import GeoCutPVModelPrefix1104

/-! Actual guarded prefix sums for cost and incident weight. All prefix
terms use the same literal summation code as the existing verifier;
there is no modular wrap in an active stage. -/
namespace ATG.GeoCutPVModelCostPrefix1104
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.GeoCutPVSum1099 ATG.GeoCutPVCost1099 ATG.GeoCutPVIncident1099
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelForall1102
open ATG.GeoCutPVModelDigits1103 ATG.GeoCutPVModelSum1103 ATG.GeoCutPVModelSumBound1103
open ATG.GeoCutPVModelPrefix1104 ATG.GeoCutPVModelEntries1104 ATG.GeoCutPVModelBest1104
open ATG.GeoCutPVModelRank1103
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem sumPref_freezeM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(f:Code (n+1))(a b q B:M.Carrier)(x:Env M n)
    (hq:q≠zeroM M)(hf:∀ j,ltM M j b→M.le (M.func f (extend j x)) B)(hcap:ltM M (mulM M b B) q):
    ∀ k,M.le b k→M.le k (lenM M a)→sumPrefM M f a b q k x=sumPrefM M f a b q b x:=by
  let t:Term (n+4):=.app (sumPrefCode f) Term.var
  let r:Term (n+4):=.app (sumPrefCode f) (Fin.cases (.var 2) (fun j=>.var j.succ))
  let F:OpenFormula (n+4):=.imp (.le (.var 2) (.var 0)) (.imp (.le (.var 0) (len (.var 1))) (.eq t r))
  apply open_induction M hi F (extend a (extend b (extend q x))) (fun k=>M.le b k→M.le k (lenM M a)→sumPrefM M f a b q k x=sumPrefM M f a b q b x)
  · intro k
    change (M.le b k→M.le k (value M (len (.var 1)) (extend k (extend a (extend b (extend q x)))))→
        value M t (extend k (extend a (extend b (extend q x))))=value M r (extend k (extend a (extend b (extend q x)))))↔_
    have ht:value M t (extend k (extend a (extend b (extend q x))))=sumPrefM M f a b q k x:=sumPrefCode_modelM M h f a b q k x
    have hr:value M r (extend k (extend a (extend b (extend q x))))=sumPrefM M f a b q b x:=by
      have he:value M r (extend k (extend a (extend b (extend q x))))=M.func (sumPrefCode f) (extend b (extend a (extend b (extend q x)))):=by
        change M.func (sumPrefCode f) _=_;congr 1;funext j;cases j using Fin.cases <;>rfl
      rw [he,sumPrefCode_modelM M h]
    rw [value_lenM,ht,hr];rfl
  · intro hb0 _;rw [le_zero_eq M h hi _ hb0]
  · intro k ih hbk hkl
    by_cases he:b=succM M k
    · rw [he]
    · have hb':M.le b k:=lt_succ_implies_leM M h hi hb _ _ ⟨hbk,he⟩
      have hk:= (succ_leM M h _ _).mp hkl
      rw [sumPref_stepM M h hi hb f a b q B k x hk hq hf hcap,if_neg (fun hh=>lt_not_reverse M h hi hb hh hb')]
      exact ih hb' hk.1

def guardModM (M:Structure)(b a:M.Carrier):M.Carrier:=mulM M (succM M b) (succM M a)

theorem guardMod_nonzeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(b a:M.Carrier):guardModM M b a≠zeroM M:=by
  intro he;have H:=product_guardM M h hi hb b a
  change ltM M (mulM M b a) (guardModM M b a) at H
  rw [he] at H;exact H.2 (le_zero_eq M h hi _ H.1)

def costPrefM (M:Structure)(q n a s k:M.Carrier):M.Carrier:=
  sumPrefM M (.compose costEntryT) a (mulM M n n) (guardModM M (mulM M n n) a) k ![q,n,a,s]

def incPrefM (M:Structure)(q n a w i v k:M.Carrier):M.Carrier:=
  sumPrefM M (.compose entryT) a n (guardModM M n a) k ![q,n,a,w,i,v]

def incM (M:Structure)(q n a w i v:M.Carrier):M.Carrier:=M.func incidentCode ![q,n,a,w,i,v]

def costPrefCode : Code 5:=.compose
  (.app (sumPrefCode (.compose costEntryT)) ![.var 0,.var 3,mul (.var 2) (.var 2),costBoundT (.var 2) (.var 3),.var 1,.var 2,.var 3,.var 4])

def incPrefCode : Code 7:=.compose
  (.app (sumPrefCode (.compose entryT)) ![.var 0,.var 3,.var 2,mul (succ (.var 2)) (succ (.var 3)),.var 1,.var 2,.var 3,.var 4,.var 5,.var 6])

theorem costPrefCode_modelM (M:Structure)(h:AxModel M)(q n a s k:M.Carrier):
    M.func costPrefCode (extend k ![q,n,a,s])=costPrefM M q n a s k:=by
  unfold costPrefCode costPrefM;rw [model_compose M h]
  have he:value M (.app (sumPrefCode (.compose costEntryT)) ![.var 0,.var 3,mul (.var 2) (.var 2),costBoundT (.var 2) (.var 3),.var 1,.var 2,.var 3,.var 4])
    (extend k ![q,n,a,s])=M.func (sumPrefCode (.compose costEntryT)) (extend k (extend a (extend (mulM M n n) (extend (guardModM M (mulM M n n) a) ![q,n,a,s])))):=by
    change M.func (sumPrefCode (.compose costEntryT)) _=_;congr 1;funext i;fin_cases i <;>try rfl
    · exact value_mulM M _ _ _
    · change value M (costBoundT (.var 2) (.var 3)) (extend k ![q,n,a,s])=guardModM M (mulM M n n) a
      unfold costBoundT guardModM;rw [value_mulM,value_succM,value_succM,value_mulM];rfl
  rw [he,sumPrefCode_modelM M h]

theorem incPrefCode_modelM (M:Structure)(h:AxModel M)(q n a w i v k:M.Carrier):
    M.func incPrefCode (extend k ![q,n,a,w,i,v])=incPrefM M q n a w i v k:=by
  unfold incPrefCode incPrefM;rw [model_compose M h]
  have he:value M (.app (sumPrefCode (.compose entryT)) ![.var 0,.var 3,.var 2,mul (succ (.var 2)) (succ (.var 3)),.var 1,.var 2,.var 3,.var 4,.var 5,.var 6])
    (extend k ![q,n,a,w,i,v])=M.func (sumPrefCode (.compose entryT)) (extend k (extend a (extend n (extend (guardModM M n a) ![q,n,a,w,i,v])))):=by
    change M.func (sumPrefCode (.compose entryT)) _=_;congr 1;funext j;fin_cases j <;>try rfl
    change value M (mul (succ (.var 2)) (succ (.var 3))) (extend k ![q,n,a,w,i,v])=guardModM M n a
    unfold guardModM;rw [value_mulM,value_succM,value_succM];rfl
  rw [he,sumPrefCode_modelM M h]

theorem costPref_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s:M.Carrier):
    costPrefM M q n a s (zeroM M)=zeroM M:=sumPref_zeroM M h hi hb _ _ _ _ _

theorem incPref_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a w i v:M.Carrier):
    incPrefM M q n a w i v (zeroM M)=zeroM M:=sumPref_zeroM M h hi hb _ _ _ _ _

theorem costPref_addM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s k:M.Carrier)
    (hk:ltM M k (lenM M a))(hk':ltM M k (mulM M n n)):
    costPrefM M q n a s (succM M k)=addM M (costPrefM M q n a s k) (costEntryM M q n a s k):=by
  unfold costPrefM
  rw [sumPref_stepM M h hi hb _ _ _ _ a k _ hk (guardMod_nonzeroM M h hi hb _ _) (fun j _=>by rw [model_compose M h];exact costEntry_boundM M h hi hb _ _ _ _ _) (product_guardM M h hi hb _ _),if_pos hk',model_compose M h,costEntry_modelM M h hi hb]

theorem incPref_addM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a w i v k:M.Carrier)
    (hk:ltM M k (lenM M a))(hk':ltM M k n):
    incPrefM M q n a w i v (succM M k)=addM M (incPrefM M q n a w i v k) (incidentEntryM M q n a w i v k):=by
  unfold incPrefM
  rw [sumPref_stepM M h hi hb _ _ _ _ a k _ hk (guardMod_nonzeroM M h hi hb _ _) (fun j _=>by rw [model_compose M h];exact incidentEntry_boundM M h hi hb _ _ _ _ _ _ _) (product_guardM M h hi hb _ _),if_pos hk',model_compose M h,entryT_modelM M h hi hb]

theorem score_prefixM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a s:M.Carrier)
    (H:LegalCutM M q n a):scoreM M q n a s=costPrefM M q n a s (mulM M n n):=by
  unfold scoreM costCode costPrefM
  rw [model_compose M h,sumT_modelM]
  unfold costBoundT
  simp only [value_mulM,value_succM]
  change sumM M (.compose costEntryT) a (mulM M n n) (guardModM M (mulM M n n) a) ![q,n,a,s]=_
  rw [←sumPref_fullM M h hi hb]
  exact sumPref_freezeM M h hi hb _ _ _ _ a _ (guardMod_nonzeroM M h hi hb _ _)
    (fun j _=>by rw [model_compose M h];exact costEntry_boundM M h hi hb _ _ _ _ _) (product_guardM M h hi hb _ _) _
    (legal_square_clockM M h hi hb _ _ _ H) (le_reflM M h hi _)

theorem inc_prefixM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(q n a w i v:M.Carrier)
    (H:LegalCutM M q n a):incM M q n a w i v=incPrefM M q n a w i v n:=by
  unfold incM incidentCode incPrefM
  rw [model_compose M h,sumT_modelM]
  simp only [value_mulM,value_succM]
  change sumM M (.compose entryT) a n (guardModM M n a) ![q,n,a,w,i,v]=_
  rw [←sumPref_fullM M h hi hb]
  exact sumPref_freezeM M h hi hb _ _ _ _ a _ (guardMod_nonzeroM M h hi hb _ _)
    (fun j _=>by rw [model_compose M h];exact incidentEntry_boundM M h hi hb _ _ _ _ _ _ _) (product_guardM M h hi hb _ _) _
    (legal_clockM M h hi hb _ _ _ H) (le_reflM M h hi _)

#print axioms sumPref_freezeM
#print axioms score_prefixM
#print axioms inc_prefixM
end
end ATG.GeoCutPVModelCostPrefix1104
