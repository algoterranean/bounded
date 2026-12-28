import GeoCutPVModelBisectionStep1102

/-! The exact previously formed bisection successor-edge witness now has
an arbitrary-model proof. No monotonicity or oracle property of the test
is assumed; endpoint truth/falsity is the sole logical hypothesis. -/
namespace ATG.GeoCutPVModelBisectionLoop1102
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.BinaryPVIteration ATG.BinaryPVSelect ATG.BinaryPVCompare
open ATG.BinaryPVBisectionWitness1071
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelBool1101
open ATG.GeoCutPVModelRecursion1101 ATG.GeoCutPVModelCompareLoop1101 ATG.GeoCutPVModelCompareClosed1102
open ATG.GeoCutPVModelPowerShift1102 ATG.GeoCutPVModelBisectionStep1102 ATG.GeoCutPVModelCompareInvariant1101
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def bisLoopCode {n:Nat}(p:Code (n+1)):Code (n+2):=iterCode (.compose z) (step p) boundCode

def bisVal (M:Structure){n:Nat}(p:Code (n+1))(c y:M.Carrier)(x:Env M n):M.Carrier:=
  M.func (bisLoopCode p) (extend c (extend y x))

theorem bisLoop_zeroM (M:Structure)(h:AxModel M){n:Nat}(p:Code (n+1))(y:M.Carrier)(x:Env M n):bisVal M p (zeroM M) y x=zeroM M:=by
  unfold bisVal bisLoopCode iterCode
  rw [notation_zeroM M h]
  · rw [model_compose M h,value_zM]
  · unfold boundCode;rw [model_compose M h,model_compose M h,value_zM];exact zero_leM M h _

theorem bisLoop_evenM (M:Structure)(h:AxModel M){n:Nat}(p:Code (n+1))(c y:M.Carrier)(x:Env M n)(hc:c≠zeroM M)
    (hcap:M.le (bisStepM M p (bisVal M p c y x) (lenM M c) y x) (powM M y)):
    bisVal M p (doubleM M c) y x=bisStepM M p (bisVal M p c y x) (lenM M c) y x:=by
  have he:=notation_evenM M h (.compose z) (stepCode (step p)) (stepCode (step p)) boundCode (extend y x) c hc
  have hstep:M.func (stepCode (step p)) (extend (M.func (bisLoopCode p) (extend c (extend y x))) (extend c (extend y x)))=
    bisStepM M p (bisVal M p c y x) (lenM M c) y x:=stepCode_model M h _ _ _ _
  change (M.le (M.func (stepCode (step p)) (extend (M.func (bisLoopCode p) (extend c (extend y x))) (extend c (extend y x))))
    (M.func boundCode (extend (doubleM M c) (extend y x)))→bisVal M p (doubleM M c) y x=
      M.func (stepCode (step p)) (extend (M.func (bisLoopCode p) (extend c (extend y x))) (extend c (extend y x)))) at he
  rw [hstep] at he
  unfold boundCode at he
  rw [model_compose M h,value_shM,value_oneM] at he
  exact he hcap

theorem bisLoop_oddM (M:Structure)(h:AxModel M){n:Nat}(p:Code (n+1))(c y:M.Carrier)(x:Env M n)
    (hcap:M.le (bisStepM M p (bisVal M p c y x) (lenM M c) y x) (powM M y)):
    bisVal M p (succM M (doubleM M c)) y x=bisStepM M p (bisVal M p c y x) (lenM M c) y x:=by
  have he:=notation_oddM M h (.compose z) (stepCode (step p)) (stepCode (step p)) boundCode (extend y x) c
  have hstep:M.func (stepCode (step p)) (extend (M.func (bisLoopCode p) (extend c (extend y x))) (extend c (extend y x)))=
    bisStepM M p (bisVal M p c y x) (lenM M c) y x:=stepCode_model M h _ _ _ _
  change (M.le (M.func (stepCode (step p)) (extend (M.func (bisLoopCode p) (extend c (extend y x))) (extend c (extend y x))))
    (M.func boundCode (extend (succM M (doubleM M c)) (extend y x)))→bisVal M p (succM M (doubleM M c)) y x=
      M.func (stepCode (step p)) (extend (M.func (bisLoopCode p) (extend c (extend y x))) (extend c (extend y x)))) at he
  rw [hstep] at he
  unfold boundCode at he
  rw [model_compose M h,value_shM,value_oneM] at he
  exact he hcap

def minT {n:Nat}(a b:Term n):Term n:=chooseT (leT a b) a b

theorem minT_model (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(a b:Term n)(x:Env M n):
    value M (minT a b) x=minM M (value M a x) (value M b x):=by
  unfold minT;rw [chooseT_exactM M h hi,leT_correctM M h hi hb]
  unfold minM
  split <;>simp_all [one_ne_zero M h]

def ZT {n:Nat}(p:Code (n+1)):Term (n+2):=.app (bisLoopCode p) Term.var

def DT {n:Nat}:Term (n+2):=ms (sh (.var 1) one) (len (.var 0))
def HT {n:Nat}(p:Code (n+1)):Term (n+2):=add (ZT p) DT

def testAt {n:Nat}(p:Code (n+1))(t:Term (n+2)):Term (n+2):=.app p (Fin.cases t (fun j=>.var j.succ.succ))

theorem testAt_model (M:Structure){n:Nat}(p:Code (n+1))(t:Term (n+2))(c y:M.Carrier)(x:Env M n):
    value M (testAt p t) (extend c (extend y x))=M.func p (extend (value M t (extend c (extend y x))) x):=by
  change M.func p _=_;congr 1;funext j;cases j using Fin.cases <;>rfl

def bisFormula {n:Nat}(p:Code (n+1)):OpenFormula (n+2):=.imp (.le (len (.var 0)) (len (.var 1)))
  (.and (.le (HT p) (sh (.var 1) one))
    (.and (.not (.eq (testAt p (minT (ZT p) (.var 1))) z))
      (.eq (testAt p (minT (HT p) (.var 1))) z)))

theorem bisFormula_sem (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {n:Nat}(p:Code (n+1))(c y:M.Carrier)(x:Env M n):
    Holds M (extend c (extend y x)) (embedOpen (bisFormula p))↔
      (M.le (lenM M c) (lenM M y)→Bracket M p (bisVal M p c y x) (lenM M c) y x):=by
  let e:=extend c (extend y x)
  change (M.le (value M (len (.var 0)) e) (value M (len (.var 1)) e)→
    M.le (value M (HT p) e) (value M (sh (.var 1) one) e)∧
    value M (testAt p (minT (ZT p) (.var 1))) e≠value M z e∧
    value M (testAt p (minT (HT p) (.var 1))) e=value M z e)↔_
  dsimp only [e]
  simp only [value_lenM,value_shM,value_oneM,value_zM,testAt_model,minT_model M h hi hb]
  unfold HT DT; simp only [value_addM,value_mspM,value_shM,value_oneM,value_lenM]
  rfl

/-- Full arbitrary-model bracket invariant, by literal open PIND on the
actual iteration clock. -/
theorem bisLoop_bracketM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {n:Nat}(p:Code (n+1))(y:M.Carrier)(x:Env M n)
    (ht0:M.func p (extend (zeroM M) x)≠zeroM M)(hty:M.func p (extend y x)=zeroM M):
    ∀ c,M.le (lenM M c) (lenM M y)→Bracket M p (bisVal M p c y x) (lenM M c) y x:=by
  apply pind_model M h (bisFormula p) (extend y x) _ (fun c=>bisFormula_sem M h hi hb p c y x)
  · intro _;rw [bisLoop_zeroM M h,len_zeroM M h];exact bis_bracket_zero M h hi hb _ _ _ ht0 hty
  · intro c ih hc
    by_cases hz:c=zeroM M
    · subst c;rw [bisLoop_zeroM M h,len_zeroM M h];exact bis_bracket_zero M h hi hb _ _ _ ht0 hty
    · let u:=mspM M c (oneM M)
      have hlen:lenM M c=succM M (lenM M u):=len_stepM M h _ hz
      have hj:ltM M (lenM M u) (lenM M y):=(succ_leM M h _ _).mp (hlen ▸ hc)
      have hprev:=ih hj.1
      have hcap:=bis_step_cap M h hi hb p _ _ y x hj hprev
      have hnext:bisVal M p c y x=bisStepM M p (bisVal M p u y x) (lenM M u) y x:=by
        rcases binary_cases M h c with he|ho
        · have hu:u≠zeroM M:=by intro hd;apply hz;change c=doubleM M u at he;rw [hd,double_zero M h] at he;exact he
          calc
            bisVal M p c y x=bisVal M p (doubleM M u) y x:=congrArg (fun v=>bisVal M p v y x) he
            _=_:=bisLoop_evenM M h _ _ _ _ hu hcap
        · calc
            bisVal M p c y x=bisVal M p (succM M (doubleM M u)) y x:=congrArg (fun v=>bisVal M p v y x) ho
            _=_:=bisLoop_oddM M h _ _ _ _ hcap
      rw [hnext,hlen];exact bis_bracket_step M h hi hb p _ _ _ _ hj hprev

theorem witness_model (M:Structure)(h:AxModel M){n:Nat}(p:Code (n+1))(y:M.Carrier)(x:Env M n):
    M.func (witness p) (extend y x)=bisVal M p y y x:=by
  unfold witness bisVal bisLoopCode;rw [model_compose M h]
  change M.func (iterCode (.compose z) (step p) boundCode) _=_
  congr 1;funext j;cases j using Fin.cases <;>rfl

theorem witness_specM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {n:Nat}(p:Code (n+1))(y:M.Carrier)(x:Env M n)
    (ht0:M.func p (extend (zeroM M) x)≠zeroM M)(hty:M.func p (extend y x)=zeroM M):
    let w:=M.func (witness p) (extend y x)
    M.le (succM M w) y∧M.func p (extend w x)≠zeroM M∧M.func p (extend (succM M w) x)=zeroM M:=by
  rw [witness_model M h]
  dsimp only
  let w:=bisVal M p y y x
  have hi' := bisLoop_bracketM M h hi hb p y x ht0 hty y (le_reflM M h hi _)
  unfold ATG.GeoCutPVModelBisectionStep1102.Bracket at hi'
  rw [delta_at_endM M h hi hb] at hi'
  have hlt:ltM M w y:=by
    by_cases hc:M.le w y
    · refine ⟨hc,?_⟩
      intro he;apply hi'.2.1;change M.func p (extend (minM M w y) x)=zeroM M;rw [min_leftM M hc,he];exact hty
    · exfalso;apply hi'.2.1;change M.func p (extend (minM M w y) x)=zeroM M;rw [min_rightM M hc];exact hty
  have hle:= (succ_leM M h _ _).mpr hlt
  have hone:addM M w (oneM M)=succM M w:=by unfold oneM;rw [add_succM M h,add_zeroM M h]
  have hlo:=hi'.2.1
  have hhi:=hi'.2.2
  change M.func p (extend (minM M w y) x)≠zeroM M at hlo
  change M.func p (extend (minM M (addM M w (oneM M)) y) x)=zeroM M at hhi
  rw [min_leftM M hlt.1] at hlo
  rw [hone,min_leftM M hle] at hhi
  exact ⟨hle,hlo,hhi⟩

#print axioms bisLoop_bracketM
#print axioms witness_specM
end
end ATG.GeoCutPVModelBisectionLoop1102
