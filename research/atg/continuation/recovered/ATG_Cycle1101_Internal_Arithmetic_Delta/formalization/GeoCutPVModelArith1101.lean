import GeoCutPVInternalSideLaws1100
import BinaryPVInheritedInduction

/-! Foundational arbitrary-model arithmetic, from the literal PV base
axioms and ordinary induction restricted to actual open formulas. No
standard-model arithmetic or arbitrary-predicate induction is assumed. -/
namespace ATG.GeoCutPVModelArith1101
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVInternalCaps1100
noncomputable section
set_option maxHeartbeats 3000000

def zeroM (M:Structure):M.Carrier:=M.func .zero Fin.elim0
def succM (M:Structure)(a:M.Carrier):M.Carrier:=M.func .succ (fun _=>a)
def oneM (M:Structure):M.Carrier:=succM M (zeroM M)
def twoM (M:Structure):M.Carrier:=succM M (oneM M)
def addM (M:Structure)(a b:M.Carrier):M.Carrier:=M.func .add ![a,b]
def mulM (M:Structure)(a b:M.Carrier):M.Carrier:=M.func .mul ![a,b]
def mspM (M:Structure)(a b:M.Carrier):M.Carrier:=M.func .msp ![a,b]
def lenM (M:Structure)(a:M.Carrier):M.Carrier:=M.func .len (fun _=>a)
def shM (M:Structure)(a b:M.Carrier):M.Carrier:=M.func .smash ![a,b]

theorem value_zM (M:Structure){n:Nat}(x:Env M n):value M z x=zeroM M:=by
  change M.func .zero _=_
  congr 1;funext i;exact Fin.elim0 i

theorem value_succM (M:Structure){n:Nat}(t:Term n)(x:Env M n):value M (succ t) x=succM M (value M t x):=rfl

theorem value_oneM (M:Structure){n:Nat}(x:Env M n):value M one x=oneM M:=by
  unfold one oneM;rw [value_succM,value_zM]

theorem value_twoM (M:Structure){n:Nat}(x:Env M n):value M two x=twoM M:=by
  unfold two twoM;rw [value_succM,value_oneM]

theorem value_addM (M:Structure){n:Nat}(a b:Term n)(x:Env M n):value M (add a b) x=addM M (value M a x) (value M b x):=by
  change M.func .add _=_;congr 1;funext j;fin_cases j <;>rfl

theorem value_mulM (M:Structure){n:Nat}(a b:Term n)(x:Env M n):value M (mul a b) x=mulM M (value M a x) (value M b x):=by
  change M.func .mul _=_;congr 1;funext j;fin_cases j <;>rfl

theorem value_mspM (M:Structure){n:Nat}(a b:Term n)(x:Env M n):value M (ms a b) x=mspM M (value M a x) (value M b x):=by
  change M.func .msp _=_;congr 1;funext j;fin_cases j <;>rfl

theorem value_lenM (M:Structure){n:Nat}(a:Term n)(x:Env M n):value M (len a) x=lenM M (value M a x):=rfl

theorem value_shM (M:Structure){n:Nat}(a b:Term n)(x:Env M n):value M (sh a b) x=shM M (value M a x) (value M b x):=by
  change M.func .smash _=_;congr 1;funext j;fin_cases j <;>rfl

/-- Only induction for actual open formulas with finitely many parameters.
    This is a sub-scheme of ordinary T₂¹ induction. -/
def OpenINDModel (M:Structure):Prop:=∀ {n:Nat}(p:OpenFormula (n+1))(x:Env M n),
    Holds M x (ordinaryIND (.openF p))

theorem open_induction (M:Structure)(h:OpenINDModel M){n:Nat}(p:OpenFormula (n+1))(x:Env M n)
    (P:M.Carrier→Prop)(hp:∀ y,Holds M (extend y x) (embedOpen p)↔P y)
    (hb:P (zeroM M))(hs:∀ y,P y→P (succM M y)):∀ y,P y:=by
  have hI:=h p x
  change Holds M x (.imp (instanceOf (embedOpen p) z)
    (.imp (.all (.imp (embedOpen p) (ordinaryParent (.openF p)))) (.all (embedOpen p)))) at hI
  intro y
  apply (hp y).mp
  apply hI
  · rw [holds_instance,value_zM]
    exact (hp _).mpr hb
  · intro w hw
    change Holds M (extend w x) (subst (Fin.cases (succ (.var 0)) (fun j=>.var j.succ)) (embedOpen p))
    rw [holds_subst,successor_env]
    exact (hp _).mpr (hs w ((hp w).mp hw))

theorem add_zeroM (M:Structure)(h:AxModel M)(a:M.Carrier):addM M a (zeroM M)=a:=by
  have ha:=h _ (.base (.eq (add x z) x) (by simp [basic12])) ![a,a]
  change value M (add x z) ![a,a]=value M x ![a,a] at ha
  rw [value_addM,value_zM] at ha;exact ha

theorem add_succM (M:Structure)(h:AxModel M)(a b:M.Carrier):addM M a (succM M b)=succM M (addM M a b):=by
  have ha:=h _ (.base (.eq (add x (succ y)) (succ (add x y))) (by simp [basic12])) ![a,b]
  change value M (add x (succ y)) ![a,b]=value M (succ (add x y)) ![a,b] at ha
  rw [value_addM,value_succM,value_succM,value_addM] at ha;exact ha

theorem zero_leM (M:Structure)(h:AxModel M)(a:M.Carrier):M.le (zeroM M) a:=model_zero_le M h a

theorem succ_leM (M:Structure)(h:AxModel M)(a b:M.Carrier):
    M.le (succM M a) b↔M.le a b∧a≠b:=by
  have ha:=h _ (.base (iffF (.le (succ y) x) (.and (.le y x) (.not (.eq y x)))) (by simp [basic12])) ![b,a]
  change (M.le (value M (succ y) ![b,a]) (value M x ![b,a])→
    M.le (value M y ![b,a]) (value M x ![b,a])∧value M y ![b,a]≠value M x ![b,a])∧
    ((M.le (value M y ![b,a]) (value M x ![b,a])∧value M y ![b,a]≠value M x ![b,a])→
      M.le (value M (succ y) ![b,a]) (value M x ![b,a])) at ha
  rw [value_succM] at ha
  exact ⟨ha.1,ha.2⟩

theorem not_succ_le_self (M:Structure)(h:AxModel M)(a:M.Carrier):¬M.le (succM M a) a:=by
  intro ha; exact ((succ_leM M h _ _).mp ha).2 rfl

theorem succ_ne_zero (M:Structure)(h:AxModel M)(a:M.Carrier):succM M a≠zeroM M:=by
  intro he;apply not_succ_le_self M h a;rw [he];exact zero_leM M h a

theorem one_ne_zero (M:Structure)(h:AxModel M):oneM M≠zeroM M:=succ_ne_zero M h _

theorem right_mono (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(b:M.Carrier):
    ∀ a,M.le a b→M.le a (succM M b):=by
  let p:OpenFormula 2:=.imp (.le (.var 0) (.var 1)) (.le (.var 0) (succ (.var 1)))
  apply open_induction M hi p ![b] (fun a=>M.le a b→M.le a (succM M b))
  · intro a; rfl
  · intro _;exact zero_leM M h _
  · intro a ih ha
    have hp: M.le a b∧a≠b:=(succ_leM M h _ _).mp ha
    apply (succ_leM M h _ _).mpr
    refine ⟨ih hp.1,?_⟩
    intro he
    exact not_succ_le_self M h b (he ▸ hp.1)

theorem le_reflM (M:Structure)(h:AxModel M)(hi:OpenINDModel M):∀ a,M.le a a:=by
  let p:OpenFormula 1:=.le (.var 0) (.var 0)
  apply open_induction M hi p Fin.elim0 (fun a=>M.le a a)
  · intro a;rfl
  · exact zero_leM M h _
  · intro a ih
    apply (succ_leM M h _ _).mpr
    refine ⟨right_mono M h hi a a ih,?_⟩
    intro he;exact not_succ_le_self M h a (he ▸ ih)

theorem succ_le_succM (M:Structure)(h:AxModel M)(hi:OpenINDModel M){a b:M.Carrier}(hab:M.le a b):M.le (succM M a) (succM M b):=by
  apply (succ_leM M h _ _).mpr
  refine ⟨right_mono M h hi b a hab,?_⟩
  intro he;exact not_succ_le_self M h b (he ▸ hab)

theorem add_ge_left (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):∀ b,M.le a (addM M a b):=by
  let p:OpenFormula 2:=.le (.var 1) (add (.var 1) (.var 0))
  apply open_induction M hi p ![a] (fun b=>M.le a (addM M a b))
  · intro b; change M.le a (value M (add (.var 1) (.var 0)) (extend b ![a]))↔_
    rw [value_addM];rfl
  · rw [add_zeroM M h];exact le_reflM M h hi _
  · intro b ih;rw [add_succM M h];exact right_mono M h hi _ _ ih

theorem add_ge_right (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):∀ b,M.le b (addM M a b):=by
  let p:OpenFormula 2:=.le (.var 0) (add (.var 1) (.var 0))
  apply open_induction M hi p ![a] (fun b=>M.le b (addM M a b))
  · intro b; change M.le b (value M (add (.var 1) (.var 0)) (extend b ![a]))↔_
    rw [value_addM];rfl
  · rw [add_zeroM M h];exact zero_leM M h _
  · intro b ih;rw [add_succM M h];exact succ_le_succM M h hi ih

theorem mul_zeroM (M:Structure)(h:AxModel M)(a:M.Carrier):mulM M a (zeroM M)=zeroM M:=by
  have ha:=h _ (.base (.eq (mul x z) z) (by simp [basic12])) ![a,a]
  change value M (mul x z) ![a,a]=value M z ![a,a] at ha
  rw [value_mulM,value_zM] at ha;exact ha

theorem mul_succM (M:Structure)(h:AxModel M)(a b:M.Carrier):mulM M a (succM M b)=addM M (mulM M a b) a:=by
  have ha:=h _ (.base (.eq (mul x (succ y)) (add (mul x y) x)) (by simp [basic12])) ![a,b]
  change value M (mul x (succ y)) ![a,b]=value M (add (mul x y) x) ![a,b] at ha
  rw [value_mulM,value_succM,value_addM,value_mulM] at ha;exact ha

theorem msp_zeroM (M:Structure)(h:AxModel M)(a:M.Carrier):mspM M a (zeroM M)=a:=by
  have ha:=h _ (.base (.eq (ms x z) x) (by simp [basic12])) ![a,a]
  change value M (ms x z) ![a,a]=value M x ![a,a] at ha
  rw [value_mspM,value_zM] at ha;exact ha

theorem msp_parityM (M:Structure)(h:AxModel M)(a b:M.Carrier):
    mspM M a b=mulM M (twoM M) (mspM M a (succM M b))∨
    mspM M a b=succM M (mulM M (twoM M) (mspM M a (succM M b))):=by
  have ha:=h _ (.base (.or (.eq (ms x y) (mul two (ms x (succ y)))) (.eq (ms x y) (succ (mul two (ms x (succ y)))))) (by simp [basic12])) ![a,b]
  change value M (ms x y) ![a,b]=value M (mul two (ms x (succ y))) ![a,b]∨
    value M (ms x y) ![a,b]=value M (succ (mul two (ms x (succ y)))) ![a,b] at ha
  simp only [value_mspM,value_mulM,value_succM,value_twoM] at ha; exact ha

theorem binary_cases (M:Structure)(h:AxModel M)(a:M.Carrier):
    a=mulM M (twoM M) (mspM M a (oneM M)) ∨
      a=succM M (mulM M (twoM M) (mspM M a (oneM M))):=by
  have ha:=msp_parityM M h a (zeroM M);rw [msp_zeroM M h] at ha;exact ha

#print axioms add_ge_left
#print axioms add_ge_right
#print axioms binary_cases
end
end ATG.GeoCutPVModelArith1101
