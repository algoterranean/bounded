import GeoSISPVSums1097
import GeoSISPVForall1097

/-! Generic formed exact finite sum, with a numeric bound and a supplied
    bit-length clock. All stages are capped by a positive modulus. -/
namespace ATG.GeoCutPVSum1099
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut
open ATG.GeoSISPVArithmetic1096 ATG.GeoSISPVSums1097 ATG.GeoSISLift1095
noncomputable section
set_option maxHeartbeats 3000000

def sumArg {n:Nat}(f:Code (n+1)):Term (n+4):=
  .app f (Fin.cases (.var 1) (fun i=>.var i.succ.succ.succ.succ))

theorem sumArg_exact {n:Nat}(f:Code (n+1))(s j b q:Nat)(x:Args n):
    evalTerm (sumArg f) (stepArgs s j (push b (push q x)))=evalCode f (push j x):=by
  change evalCode f _=_
  congr 1
  funext i; cases i using Fin.cases <;> rfl

def sumStepG {n:Nat}(f:Code (n+1)):Code (n+4):=.compose
  (chooseT (.var 3) (chooseT (leT (succ (.var 1)) (.var 2))
    (modT (add (.var 0) (sumArg f)) (.var 3)) (.var 0)) z)

theorem sumStepG_exact {n:Nat}(f:Code (n+1))(s j b q:Nat)(x:Args n):
    evalCode (sumStepG f) (stepArgs s j (push b (push q x)))=
      if q=0 then 0 else if j<b then (s+evalCode f (push j x))%q else s:=by
  change evalTerm (chooseT (.var 3) (chooseT (leT (succ (.var 1)) (.var 2))
    (modT (add (.var 0) (sumArg f)) (.var 3)) (.var 0)) z) _=_
  rw [chooseTerm_exact,chooseTerm_exact,leTerm_exact,modTerm_exact]
  rw [show evalTerm (add (.var 0) (sumArg f)) (stepArgs s j (push b (push q x))) =
      s+evalCode f (push j x) by change s+evalTerm (sumArg f) _=_; rw [sumArg_exact]]
  change (if q=0 then 0 else if (if j+1≤b then 1 else 0)=0 then s else
    (s+evalCode f (push j x))%q)=_
  by_cases h:j<b <;> simp [show j+1≤b ↔ j<b by omega,h]

def sumStageG {n:Nat}(f:Code (n+1))(b q:Nat)(x:Args n)(k:Nat):Nat:=
  stage (.compose z) (sumStepG f) (push b (push q x)) k

theorem sumStageG_exact {n:Nat}(f:Code (n+1))(b q:Nat)(x:Args n)(k:Nat):
    sumStageG f b q x k=if q=0 then 0 else
      sumN (min k b) (fun j=>evalCode f (push j x))%q:=by
  induction k with
  | zero => simp [sumStageG,stage,evalCode,evalTerm,z,sumN]
  | succ k ih =>
    change evalCode (sumStepG f) (stepArgs (sumStageG f b q x k) k (push b (push q x)))=_
    rw [sumStepG_exact,ih]
    by_cases hq:q=0
    · simp [hq]
    · simp only [hq,if_false]
      by_cases hk:k<b
      · rw [if_pos hk,Nat.min_eq_left (by omega : k≤b),Nat.min_eq_left (by omega : k+1≤b),sumN,Nat.mod_add_mod]
      · rw [if_neg hk,Nat.min_eq_right (by omega : b≤k),Nat.min_eq_right (by omega : b≤k+1)]

def sumCodeG {n:Nat}(f:Code (n+1)):Code (n+3):=
  iterCode (.compose z) (sumStepG f) (.compose (.var 2))

theorem sumCodeG_exact {n:Nat}(f:Code (n+1))(c b q:Nat)(x:Args n):
    evalCode (sumCodeG f) (push c (push b (push q x)))=if q=0 then 0 else
      sumN (min c.size b) (fun j=>evalCode f (push j x))%q:=by
  have hb : ∀ d:Nat,sumStageG f b q x d.size≤q:=by
    intro d; rw [sumStageG_exact]
    by_cases hq:q=0
    · simp [hq]
    · simp only [hq,if_false]; exact Nat.le_of_lt (Nat.mod_lt _ (by omega))
  unfold sumCodeG
  rw [iter_eval (.compose z) (sumStepG f) (.compose (.var 2)) (push b (push q x)) (fun d=>hb d)]
  exact sumStageG_exact _ _ _ _ _

def sumT {n:Nat}(f:Term (n+1))(c b q:Term n):Term n:=
  .app (sumCodeG (.compose f)) (Fin.cases c (Fin.cases b (Fin.cases q Term.var)))

theorem sumT_exact {n:Nat}(f:Term (n+1))(c b q:Term n)(x:Args n):
    evalTerm (sumT f c b q) x=if evalTerm q x=0 then 0 else
      sumN (min (evalTerm c x).size (evalTerm b x)) (fun j=>evalTerm f (push j x))%evalTerm q x:=by
  let args : Fin (n+3) → Term n := Fin.cases c (Fin.cases b (Fin.cases q Term.var))
  change evalCode (sumCodeG (.compose f)) (fun i=>evalTerm (args i) x)=_
  have he:(fun i : Fin (n+3)=>evalTerm (args i) x)=
      push (evalTerm c x) (push (evalTerm b x) (push (evalTerm q x) x)):=by
    funext i; cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases with
      | zero=>rfl
      | succ i=>cases i using Fin.cases <;> rfl
  rw [he,sumCodeG_exact]
  rfl

theorem sumN_le_product (n a:Nat)(f:Nat→Nat)(h:∀ j,j<n→f j≤a):sumN n f≤n*a:=by
  induction n with
  | zero=>simp [sumN]
  | succ n ih=>
    rw [sumN,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun j hj=>h j (by omega))) (h n (by omega))

theorem sumT_unmodded {n:Nat}(f:Term (n+1))(c b q:Term n)(x:Args n)
    (hl:evalTerm b x≤(evalTerm c x).size)
    (hu:sumN (evalTerm b x) (fun j=>evalTerm f (push j x))<evalTerm q x):
    evalTerm (sumT f c b q) x=sumN (evalTerm b x) (fun j=>evalTerm f (push j x)):=by
  rw [sumT_exact,if_neg (by omega),Nat.min_eq_right hl,Nat.mod_eq_of_lt hu]

#print axioms sumT_unmodded
end
end ATG.GeoCutPVSum1099
