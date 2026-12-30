import GeoCutPVModelDivision1102
import GeoSISPVForall1097

/-! Internal correctness of the actual guarded universal scan, using two
open-PIND properties (successful scan, and any fixed bad index). No
unbounded induction hypothesis over all predicates is added. -/
namespace ATG.GeoCutPVModelForall1102
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVIteration
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.GeoSISPVForall1097
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelRecursion1101
open ATG.GeoCutPVModelCompareLoop1101 ATG.GeoCutPVModelCompareInvariant1101
open ATG.GeoCutPVModelCompareClosed1102 ATG.GeoCutPVModelLength1101
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def allStepM (M:Structure){n:Nat}(p:Code (n+1))(s j b:M.Carrier)(x:Env M n):M.Carrier:=
  M.func (stepAll p) (extend s (extend j (extend b x)))
def rawFlagM (M:Structure){n:Nat}(p:Code (n+1))(c b:M.Carrier)(x:Env M n):M.Carrier:=
  M.func (rawAll p) (extend c (extend b x))

theorem lt_succ_implies_leM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(i j:M.Carrier)
    (hl:ltM M i (succM M j)):M.le i j:=by
  rcases le_totalM M h hi j i with he|he
  · exact he
  · by_cases heq:i=j
    · rw [heq];exact le_reflM M h hi _
    · have hrev: M.le (succM M j) i:=(succ_leM M h _ _).mpr ⟨he,Ne.symm heq⟩
      exact (hl.2 (le_antisymmM M h hi hb _ _ hl.1 hrev)).elim

theorem queryP_model (M:Structure){n:Nat}(p:Code (n+1))(s j b:M.Carrier)(x:Env M n):
    value M (queryP p) (extend s (extend j (extend b x)))=M.func p (extend j x):=by
  change M.func p _=_;congr 1;funext i;cases i using Fin.cases <;>rfl

theorem stepAll_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(s j b:M.Carrier)(x:Env M n):
    allStepM M p s j b x=if ltM M j b then if M.func p (extend j x)=zeroM M then zeroM M else s else s:=by
  unfold allStepM stepAll
  rw [model_compose M h,chooseT_exactM M h hi,leT_correctM M h hi hb,value_mulM]
  have hn:value M (ATG.BinaryPVNamedPower.nzT (queryP p)) (extend s (extend j (extend b x)))=nzM M (M.func p (extend j x)):=by
    change M.func ATG.BinaryPVNamedPower.nzCode (fun _=>value M (queryP p) (extend s (extend j (extend b x))))=_
    rw [queryP_model]
    change M.func ATG.BinaryPVNamedPower.nzCode (fun _=>M.func p (extend j x))=M.func ATG.BinaryPVNamedPower.nzCode (extend (M.func p (extend j x)) Fin.elim0)
    congr 1;funext i;fin_cases i;rfl
  rw [hn,nz_exactM M h hi]
  change (if (if M.le (succM M j) b then oneM M else zeroM M)=zeroM M then s else
    mulM M s (if M.func p (extend j x)=zeroM M then zeroM M else oneM M))=_
  have he:M.le (succM M j) b↔ltM M j b:=succ_leM M h _ _
  by_cases hj:ltM M j b <;> by_cases hp:M.func p (extend j x)=zeroM M <;>
    simp [he,hj,hp,one_ne_zero M h,mul_zeroM M h,mul_oneM M h hi]

theorem stepAll_boolM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(s j b:M.Carrier)(x:Env M n)
    (hs:s=zeroM M∨s=oneM M):allStepM M p s j b x=zeroM M∨allStepM M p s j b x=oneM M:=by
  rw [stepAll_model M h hi hb];split
  · split
    · exact Or.inl rfl
    · exact hs
  · exact hs

theorem rawFlag_bound (M:Structure)(h:AxModel M){n:Nat}(p:Code (n+1))(c b:M.Carrier)(x:Env M n):M.le (rawFlagM M p c b x) (oneM M):=by
  have he:=model_notation_bound M h (.compose one) (stepCode (stepAll p)) (stepCode (stepAll p)) (.compose one) (extend c (extend b x))
  rw [model_compose M h,value_oneM] at he;exact he

theorem rawFlag_bool (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(c b:M.Carrier)(x:Env M n):
    rawFlagM M p c b x=zeroM M∨rawFlagM M p c b x=oneM M:=le_one_cases M h hi hb _ (rawFlag_bound M h _ _ _ _)

theorem rawFlag_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M){n:Nat}(p:Code (n+1))(b:M.Carrier)(x:Env M n):rawFlagM M p (zeroM M) b x=oneM M:=by
  unfold rawFlagM rawAll iterCode
  rw [notation_zeroM M h]
  · rw [model_compose M h,value_oneM]
  · rw [model_compose M h,model_compose M h,value_oneM,value_oneM];exact le_reflM M h hi _

theorem rawFlag_stepM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(c b:M.Carrier)(x:Env M n)(hc:c≠zeroM M):
    rawFlagM M p c b x=allStepM M p (rawFlagM M p (mspM M c (oneM M)) b x) (lenM M (mspM M c (oneM M))) b x:=by
  let y:=mspM M c (oneM M)
  have hB: M.le (allStepM M p (rawFlagM M p y b x) (lenM M y) b x) (oneM M):=by
    rcases stepAll_boolM M h hi hb p _ _ _ x (rawFlag_bool M h hi hb p y b x) with he|he
    · rw [he];exact zero_leM M h _
    · rw [he];exact le_reflM M h hi _
  have hstep:M.func (stepCode (stepAll p)) (extend (rawFlagM M p y b x) (extend y (extend b x)))=
    allStepM M p (rawFlagM M p y b x) (lenM M y) b x:=stepCode_model M h _ _ _ _
  rcases binary_cases M h c with he|ho
  · have hy:y≠zeroM M:=by intro hz;apply hc;change c=mulM M (twoM M) y at he;rw [hz,mul_zeroM M h] at he;exact he
    have hg:=notation_evenM M h (.compose one) (stepCode (stepAll p)) (stepCode (stepAll p)) (.compose one) (extend b x) y hy
    change (M.le (M.func (stepCode (stepAll p)) (extend (rawFlagM M p y b x) (extend y (extend b x)))) (M.func (.compose one) (extend (mulM M (twoM M) y) (extend b x)))) → 
      rawFlagM M p (mulM M (twoM M) y) b x=M.func (stepCode (stepAll p)) (extend (rawFlagM M p y b x) (extend y (extend b x))) at hg
    rw [hstep,model_compose M h,value_oneM] at hg
    calc
      _=rawFlagM M p (mulM M (twoM M) y) b x:=congrArg (fun u=>rawFlagM M p u b x) he
      _=_:=hg hB
  · have hg:=notation_oddM M h (.compose one) (stepCode (stepAll p)) (stepCode (stepAll p)) (.compose one) (extend b x) y
    change (M.le (M.func (stepCode (stepAll p)) (extend (rawFlagM M p y b x) (extend y (extend b x)))) (M.func (.compose one) (extend (succM M (mulM M (twoM M) y)) (extend b x)))) → 
      rawFlagM M p (succM M (mulM M (twoM M) y)) b x=M.func (stepCode (stepAll p)) (extend (rawFlagM M p y b x) (extend y (extend b x))) at hg
    rw [hstep,model_compose M h,value_oneM] at hg
    calc
      _=rawFlagM M p (succM M (mulM M (twoM M) y)) b x:=congrArg (fun u=>rawFlagM M p u b x) ho
      _=_:=hg hB

theorem rawFlag_all_good (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(b:M.Carrier)(x:Env M n)
    (hgood:∀ i,ltM M i b→ M.func p (extend i x)≠zeroM M):∀ c,rawFlagM M p c b x=oneM M:=by
  let f:OpenFormula (n+2):=.eq (.app (rawAll p) Term.var) one
  apply pind_model M h f (extend b x) (fun c=>rawFlagM M p c b x=oneM M)
  · intro c;change (M.func (rawAll p) (extend c (extend b x))=value M one (extend c (extend b x)))↔_;rw [value_oneM];rfl
  · exact rawFlag_zeroM M h hi _ _ _
  · intro c ih
    by_cases hc:c=zeroM M
    · rw [hc,rawFlag_zeroM M h hi]
    · rw [rawFlag_stepM M h hi hb _ _ _ _ hc,stepAll_model M h hi hb,ih]
      split
      · rename_i hl;rw [if_neg (hgood _ hl)]
      · rfl

theorem rawFlag_bad_index (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(b:M.Carrier)(x:Env M n)(i:M.Carrier)
    (hib:ltM M i b)(hibad:M.func p (extend i x)=zeroM M):∀ c,ltM M i (lenM M c)→ rawFlagM M p c b x=zeroM M:=by
  let t:Term (n+3):=.app (rawAll p) (Fin.cases (.var 0) (fun j=>.var j.succ.succ))
  let f:OpenFormula (n+3):=.imp (.and (.le (.var 1) (len (.var 0))) (.not (.eq (.var 1) (len (.var 0))))) (.eq t z)
  apply pind_model M h f (extend i (extend b x)) (fun c=>ltM M i (lenM M c)→ rawFlagM M p c b x=zeroM M)
  · intro c
    change ((M.le i (value M (len (.var 0)) (extend c (extend i (extend b x))))∧i≠value M (len (.var 0)) (extend c (extend i (extend b x)))) → 
      value M t (extend c (extend i (extend b x)))=value M z (extend c (extend i (extend b x))))↔_
    have ht:value M t (extend c (extend i (extend b x)))=rawFlagM M p c b x:=by
      change M.func (rawAll p) _=_;congr 1;funext j;cases j using Fin.cases <;>rfl
    rw [ht,value_lenM,value_zM];rfl
  · intro hbad;rw [len_zeroM M h] at hbad
    exact (hbad.2 (le_zero_eq M h hi i hbad.1)).elim
  · intro c ih hcLen
    by_cases hc:c=zeroM M
    · subst c;rw [len_zeroM M h] at hcLen;exact (hcLen.2 (le_zero_eq M h hi i hcLen.1)).elim
    · let u:=mspM M c (oneM M)
      have hlen:lenM M c=succM M (lenM M u):=len_stepM M h _ hc
      rw [hlen] at hcLen
      have hle:=lt_succ_implies_leM M h hi hb _ _ hcLen
      rw [rawFlag_stepM M h hi hb _ _ _ _ hc,stepAll_model M h hi hb]
      change (if ltM M (lenM M u) b then if M.func p (extend (lenM M u) x)=zeroM M then zeroM M else rawFlagM M p u b x else rawFlagM M p u b x)=zeroM M
      by_cases he:i=lenM M u
      · rw [←he,if_pos hib,if_pos hibad]
      · have h0:=ih ⟨hle,he⟩;change rawFlagM M p u b x=zeroM M at h0
        rw [h0];split
        · split <;>rfl
        · rfl

theorem fullAll_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(c b:M.Carrier)(x:Env M n):
    M.func (fullAll p) (extend c (extend b x))=oneM M↔
    M.le b (lenM M c)∧∀ i,ltM M i b→ M.func p (extend i x)≠zeroM M:=by
  unfold fullAll
  rw [model_compose M h,chooseT_exactM M h hi,leT_correctM M h hi hb,value_zM]
  change (if (if M.le b (lenM M c) then oneM M else zeroM M)=zeroM M then zeroM M else rawFlagM M p c b x)=oneM M↔_
  by_cases hc:M.le b (lenM M c)
  · simp only [hc,if_true,one_ne_zero M h,if_false,true_and]
    constructor
    · intro he i hib ht
      have hil:ltM M i (lenM M c):=by
        refine ⟨le_transM M h hi hb _ _ hc _ hib.1,?_⟩
        intro hh
        have h1:M.le (lenM M c) b:=by simpa only [hh] using hib.1
        have he':lenM M c=b:=le_antisymmM M h hi hb _ _ h1 hc
        exact hib.2 (hh.trans he')
      have h0:=rawFlag_bad_index M h hi hb p b x i hib ht c hil
      exact one_ne_zero M h (he.symm.trans h0)
    · intro hgood;exact rawFlag_all_good M h hi hb p b x hgood c
  · simp [hc,Ne.symm (one_ne_zero M h)]

theorem allT_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Term (n+1))(c b:Term n)(x:Env M n):
    value M (allT p c b) x=oneM M↔M.le (value M b x) (lenM M (value M c x))∧
      ∀ i,ltM M i (value M b x)→ value M p (extend i x)≠zeroM M:=by
  have he:value M (allT p c b) x=M.func (fullAll (.compose p)) (extend (value M c x) (extend (value M b x) x)):=by
    change M.func (fullAll (.compose p)) _=_;congr 1;funext j;cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases <;>rfl
  rw [he,fullAll_model M h hi hb];simp only [model_compose M h]

#print axioms rawFlag_all_good
#print axioms rawFlag_bad_index
#print axioms allT_model
end
end ATG.GeoCutPVModelForall1102
