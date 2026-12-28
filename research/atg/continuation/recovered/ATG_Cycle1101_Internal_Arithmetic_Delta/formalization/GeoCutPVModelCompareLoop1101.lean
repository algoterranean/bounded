import GeoCutPVModelCompareInvariant1101

/-! Full actual comparator recursion is internally correct whenever the
supplied clock covers the lengths of both operands. The sole remaining
comparison interface is the actual clockAdd length guarantee. -/
namespace ATG.GeoCutPVModelCompareLoop1101
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVCompare ATG.BinaryPVIteration
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelRecursion1101 ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelCompareInvariant1101
noncomputable section
set_option maxHeartbeats 4000000

theorem pind_model (M:Structure)(h:AxModel M){n:Nat}(p:OpenFormula (n+1))(x:Env M n)
    (P:M.Carrier→Prop)(hp:∀ c,Holds M (extend c x) (embedOpen p)↔P c)
    (h0:P (zeroM M))(hs:∀ c,P (mspM M c (oneM M))→P c):∀ c,P c:=by
  have hI:=h _ (.induction p) x
  intro c;apply (hp c).mp
  apply hI
  · change Holds M x (instanceOf (embedOpen p) z)
    rw [holds_instance,value_zM];exact (hp _).mpr h0
  · intro y hy
    apply (hp y).mpr
    apply hs
    change Holds M (extend y x) (subst (Fin.cases (ms (.var 0) one) (fun j=>.var j.succ)) (embedOpen p)) at hy
    rw [holds_subst] at hy
    have he:envSub M (extend y x) (Fin.cases (ms (.var 0) one) (fun j=>.var j.succ))=extend (mspM M y (oneM M)) x:=by
      funext j;cases j using Fin.cases with
      | zero=>change value M (ms (.var 0) one) (extend y x)=_;rw [value_mspM,value_oneM];rfl
      | succ j=>rfl
    rw [he] at hy;exact (hp _).mp hy

theorem stepCode_model (M:Structure)(h:AxModel M){n:Nat}(st:Code (n+2))(z u:M.Carrier)(x:Env M n):
    M.func (stepCode st) (extend z (extend u x))=M.func st (extend z (extend (lenM M u) x)):=by
  unfold stepCode;rw [model_compose M h]
  change M.func st _=_;congr 1
  funext i;cases i using Fin.cases with
  | zero=>rfl
  | succ i=>cases i using Fin.cases <;>rfl

def flagM (M:Structure)(c a b:M.Carrier):M.Carrier:=M.func leLoop (extend c ![a,b])

theorem flag_boundM (M:Structure)(h:AxModel M)(c a b:M.Carrier):M.le (flagM M c a b) (oneM M):=by
  have hh:=model_notation_bound M h (.compose one) (stepCode leStep) (stepCode leStep) (.compose one) (extend c ![a,b])
  rw [model_compose M h,value_oneM] at hh
  exact hh

theorem le_one_cases (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(v:M.Carrier)(hv:M.le v (oneM M)):
    v=zeroM M∨v=oneM M:=by
  rcases predecessorM M h hi hb v with hv0|⟨y,_,he⟩
  · exact Or.inl hv0
  · right
    rw [←he] at hv
    have hy:M.le y (zeroM M):=succ_le_cancelM M h hi _ _ hv
    rw [←he,le_zero_eq M h hi _ hy];rfl

theorem flag_booleanM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(c a b:M.Carrier):
    flagM M c a b=zeroM M∨flagM M c a b=oneM M:=le_one_cases M h hi hb _ (flag_boundM M h c a b)

theorem flag_zeroM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a b:M.Carrier):flagM M (zeroM M) a b=oneM M:=by
  unfold flagM leLoop iterCode
  rw [notation_zeroM M h]
  · rw [model_compose M h,value_oneM]
  · rw [model_compose M h,model_compose M h,value_oneM,value_oneM];exact le_reflM M h hi _

theorem flag_step_cap (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(y a b:M.Carrier):
    M.le (compStepM M (flagM M y a b) (lenM M y) a b) (oneM M):=by
  rcases leStep_booleanM M h hi _ _ _ _ (flag_booleanM M h hi hb y a b) with he|he
  · rw [he];exact zero_leM M h _
  · rw [he];exact le_reflM M h hi _

theorem stepCode_flag (M:Structure)(h:AxModel M)(z y a b:M.Carrier):
    M.func (stepCode leStep) (extend z (extend y ![a,b]))=compStepM M z (lenM M y) a b:=by
  rw [stepCode_model M h]
  change M.func leStep _=M.func leStep _;rfl

theorem flag_evenM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b y:M.Carrier)(hy:y≠zeroM M):
    flagM M (doubleM M y) a b=compStepM M (flagM M y a b) (lenM M y) a b:=by
  have hc:=flag_step_cap M h hi hb y a b
  have hd:=notation_evenM M h (.compose one) (stepCode leStep) (stepCode leStep) (.compose one) ![a,b] y hy
  have hr:M.func (stepCode leStep) (extend (M.func (.notation (.compose one) (stepCode leStep) (stepCode leStep) (.compose one)) (extend y ![a,b])) (extend y ![a,b]))=
      compStepM M (flagM M y a b) (lenM M y) a b:=stepCode_flag M h _ _ _ _
  rw [hr,model_compose M h,value_oneM] at hd
  exact hd hc

theorem flag_oddM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b y:M.Carrier):
    flagM M (succM M (doubleM M y)) a b=compStepM M (flagM M y a b) (lenM M y) a b:=by
  have hc:=flag_step_cap M h hi hb y a b
  have hd:=notation_oddM M h (.compose one) (stepCode leStep) (stepCode leStep) (.compose one) ![a,b] y
  have hr:M.func (stepCode leStep) (extend (M.func (.notation (.compose one) (stepCode leStep) (stepCode leStep) (.compose one)) (extend y ![a,b])) (extend y ![a,b]))=
      compStepM M (flagM M y a b) (lenM M y) a b:=stepCode_flag M h _ _ _ _
  rw [hr,model_compose M h,value_oneM] at hd
  exact hd hc

/-- The actual comparator-loop flag obeys the invariant for every model
clock. We use the literal open PIND scheme, not meta-level Nat induction. -/
theorem compare_loop_invariant (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(a b:M.Carrier):
    ∀ c,compInvariant M a b (lenM M c) (flagM M c a b):=by
  let A:Term 3:=ms (.var 1) (len (.var 0))
  let B:Term 3:=ms (.var 2) (len (.var 0))
  let p:OpenFormula 3:=iffF (.le (.var 1) (.var 2)) (.or (.and (.le A B) (.not (.eq A B)))
    (.and (.eq A B) (.eq (.app leLoop Term.var) one)))
  apply pind_model M h p ![a,b] (fun c=>compInvariant M a b (lenM M c) (flagM M c a b))
  · intro c
    change ((M.le a b→(M.le (value M A (extend c ![a,b])) (value M B (extend c ![a,b]))∧
      value M A (extend c ![a,b])≠value M B (extend c ![a,b]))∨
      (value M A (extend c ![a,b])=value M B (extend c ![a,b])∧value M (.app leLoop Term.var) (extend c ![a,b])=value M one (extend c ![a,b])))∧
      (((M.le (value M A (extend c ![a,b])) (value M B (extend c ![a,b]))∧
      value M A (extend c ![a,b])≠value M B (extend c ![a,b]))∨
      (value M A (extend c ![a,b])=value M B (extend c ![a,b])∧value M (.app leLoop Term.var) (extend c ![a,b])=value M one (extend c ![a,b])))→M.le a b))↔_
    simp only [A,B,value_mspM,value_lenM,value_oneM]
    change ((_→_)∧(_→_))↔compInvariant M a b (lenM M c) (flagM M c a b)
    exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  · rw [len_zeroM M h,flag_zeroM M h hi]
    unfold compInvariant ltM; rw [msp_zeroM M h,msp_zeroM M h]
    constructor
    · intro hle;by_cases he:a=b
      · exact Or.inr ⟨he,rfl⟩
      · exact Or.inl ⟨hle,he⟩
    · rintro (⟨hle,_⟩|⟨rfl,_⟩)
      · exact hle
      · exact le_reflM M h hi _
  · intro c ih
    by_cases hc:c=zeroM M
    · subst c;rw [len_zeroM M h,flag_zeroM M h hi]
      unfold compInvariant ltM;rw [msp_zeroM M h,msp_zeroM M h]
      constructor
      · intro he;by_cases h0:a=b <;> simp_all
      · rintro (⟨hle,_⟩|⟨rfl,_⟩);exact hle;exact le_reflM M h hi _
    · let y:=mspM M c (oneM M)
      have hlen:lenM M c=succM M (lenM M y):=len_stepM M h _ hc
      have hflag:flagM M c a b=compStepM M (flagM M y a b) (lenM M y) a b:=by
        rcases binary_cases M h c with he|ho
        · have hy:y≠zeroM M:=by intro hz;apply hc;change c=doubleM M y at he;rw [hz,double_zero M h] at he;exact he
          calc
            flagM M c a b=flagM M (doubleM M y) a b:=congrArg (fun v=>flagM M v a b) he
            _=_:=flag_evenM M h hi hb a b y hy
        · calc
            flagM M c a b=flagM M (succM M (doubleM M y)) a b:=congrArg (fun v=>flagM M v a b) ho
            _=_:=flag_oddM M h hi hb a b y
      rw [hlen,hflag]
      exact comparison_step_invariant M h hi hb a b (lenM M y) (flagM M y a b) ih

/-- Exact comparison under a supplied sufficiently long model clock. -/
theorem comparison_flag_correct (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    (c a b:M.Carrier)(ha:M.le (lenM M a) (lenM M c))(hb':M.le (lenM M b) (lenM M c)):
    flagM M c a b=oneM M↔M.le a b:=by
  have hs:=compare_loop_invariant M h hi hb a b c
  unfold compInvariant ltM at hs
  rw [msp_after_lenM M h hi hb _ _ ha,msp_after_lenM M h hi hb _ _ hb'] at hs
  simp at hs
  exact hs.symm

#print axioms compare_loop_invariant
#print axioms comparison_flag_correct
end
end ATG.GeoCutPVModelCompareLoop1101
