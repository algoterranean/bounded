import BinaryPVSelect

/-! Actual binary numeric comparison, not a primitive relation oracle:
a low-to-high bit pass uses the most recent differing bit. -/
namespace ATG.BinaryPVCompare
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVNamedPower ATG.BinaryPVSelect
open ATG.BinaryPVIteration ATG.BinaryPVCut ATG.BinaryPVGrammarBits
noncomputable section
set_option maxHeartbeats 1500000

def bitT {n:Nat}(a j:Term n):Term n:=.app bitCode ![a,j]
def ac : Term 4:=bitT (.var 2) (.var 1)
def bc : Term 4:=bitT (.var 3) (.var 1)
def leStep:Code 4:=.compose
  (chooseT (eqBitT ac bc) (.var 0) (notT ac))
def leLoop:Code 3:=iterCode (.compose one) leStep (.compose one)
def leCode:Code 2:=.compose (.app leLoop
  ![.app clockAdd ![.var 0,.var 1],.var 0,.var 1])
def leT {n:Nat}(a b:Term n):Term n:=.app leCode ![a,b]
def eqCode:Code 2:=.compose (mul (leT (.var 0) (.var 1)) (leT (.var 1) (.var 0)))
def eqT {n:Nat}(a b:Term n):Term n:=.app eqCode ![a,b]

theorem eval_vec2 {n:Nat}(x:Args n)(a b:Term n):
    (fun j=>evalTerm (![a,b] j) x)= ![evalTerm a x,evalTerm b x]:=by
  funext j;cases j using Fin.cases with
  | zero=>rfl
  | succ j=>rw [Fin.eq_zero j];rfl

theorem eval_vec3 {n:Nat}(x:Args n)(a b c:Term n):
    (fun j=>evalTerm (![a,b,c] j) x)= ![evalTerm a x,evalTerm b x,evalTerm c x]:=by
  funext j;cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>rw [Fin.eq_zero j];rfl

theorem leStep_exact (z j a b:Nat):
    evalCode leStep (stepArgs z j ![a,b])=
      if msp a j%2=msp b j%2 then z else if msp a j%2=0 then 1 else 0:=by
  change evalCode chooseCode (fun i=>evalTerm (![eqBitT ac bc,.var 0,notT ac] i) (stepArgs z j ![a,b]))=_
  rw [eval_vec3]
  change evalCode chooseCode ![evalTerm (eqBitT ac bc) (stepArgs z j ![a,b]),z,
    evalCode notCode (fun _=>evalTerm ac (stepArgs z j ![a,b]))]=_
  rw [choose_exact,eqBit_exact]
  · have ha:evalTerm ac (stepArgs z j ![a,b])=msp a j%2:=bitCode_exact a j
    have hb:evalTerm bc (stepArgs z j ![a,b])=msp b j%2:=bitCode_exact b j
    rw [ha,hb,not_exact]
    split <;>simp_all
  · change evalCode bitCode ![a,j]≤1
    rw [bitCode_exact];omega
  · change evalCode bitCode ![b,j]≤1
    rw [bitCode_exact];omega

def leStage (a b:Nat)(j:Nat):Nat:=stage (.compose one) leStep ![a,b] j

theorem leStage_exact (a b j:Nat):
    leStage a b j≤1 ∧
      (a≤b↔msp a j<msp b j∨(msp a j=msp b j∧leStage a b j=1)):=by
  induction j with
  | zero=>
    change 1≤1∧(a≤b↔msp a 0<msp b 0∨(msp a 0=msp b 0∧1=1))
    simp [msp,Nat.le_iff_lt_or_eq]
  | succ j ih=>
    have hstep:leStage a b (j+1)=
      if msp a j%2=msp b j%2 then leStage a b j else if msp a j%2=0 then 1 else 0:=leStep_exact _ _ _ _
    have ha:=msp_parity a j
    have hb:=msp_parity b j
    have hae:msp a j=2*msp a (j+1)+(msp a j%2):=by rcases ha with h|h <;> omega
    have hbe:msp b j=2*msp b (j+1)+(msp b j%2):=by rcases hb with h|h <;> omega
    rw [hstep,ih.2]
    rcases Nat.mod_two_eq_zero_or_one (msp a j) with hA|hA <;>
      rcases Nat.mod_two_eq_zero_or_one (msp b j) with hB|hB <;>
      simp [hA,hB] at * <;> omega

theorem msp_after_size (a j:Nat)(h:a.size≤j):msp a j=0:=by
  unfold msp
  apply Nat.div_eq_of_lt
  exact (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) h)

theorem le_exact (a b:Nat):evalCode leCode ![a,b]=(if a≤b then 1 else 0):=by
  let c:=evalCode clockAdd ![a,b]
  have hc:c.size=a.size+b.size:=clockAdd_exact a b
  have hb:∀ d:Nat,stage (.compose one) leStep ![a,b] d.size≤evalCode (.compose one) (push d ![a,b]):=
    fun d=>(leStage_exact a b d.size).1
  change evalCode leLoop (fun j=>evalTerm (![.app clockAdd ![.var 0,.var 1],.var 0,.var 1] j) ![a,b])=_
  rw [eval_vec3]
  have he:evalTerm (.app clockAdd ![.var 0,.var 1]) ![a,b]=c:=by
    change evalCode clockAdd (fun j=>evalTerm (![.var 0,.var 1] j) ![a,b])=_
    rw [eval_vec2];rfl
  rw [he]
  change evalCode leLoop (push c ![a,b])=_
  rw [leLoop,iter_eval _ _ _ _ hb]
  change leStage a b c.size=_
  have hp:=leStage_exact a b c.size
  rw [msp_after_size a _ (by omega),msp_after_size b _ (by omega)] at hp
  by_cases h:a≤b
  · rw [if_pos h]
    rcases hp.2.mp h with hlt|he
    · omega
    · exact he.2
  · rw [if_neg h]
    have hn:leStage a b c.size≠1:=fun he=>h (hp.2.mpr (Or.inr ⟨rfl,he⟩))
    omega

theorem eq_exact (a b:Nat):evalCode eqCode ![a,b]=(if a=b then 1 else 0):=by
  change evalTerm (leT (.var 0) (.var 1)) ![a,b]*evalTerm (leT (.var 1) (.var 0)) ![a,b]=_
  change evalCode leCode (fun j=>evalTerm (![.var 0,.var 1] j) ![a,b])*
    evalCode leCode (fun j=>evalTerm (![.var 1,.var 0] j) ![a,b])=_
  rw [eval_vec2,eval_vec2]
  change evalCode leCode ![a,b]*evalCode leCode ![b,a]=_
  rw [le_exact,le_exact]
  by_cases h:a=b
  · subst b;simp
  · rcases Nat.lt_or_gt_of_ne h with hl|hr
    · simp [h,hl.le,not_le.mpr hl]
    · simp [h,hr.le,not_le.mpr hr]

#print axioms eval_vec2
#print axioms eval_vec3
#print axioms leStep_exact
#print axioms leStage_exact
#print axioms msp_after_size
#print axioms le_exact
#print axioms eq_exact
end
end ATG.BinaryPVCompare
