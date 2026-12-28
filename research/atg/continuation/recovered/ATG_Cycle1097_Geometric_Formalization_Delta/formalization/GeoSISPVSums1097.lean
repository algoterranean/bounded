import GeoSISPVArithmetic1096
import GeoSISMarkedTotal1096
namespace ATG.GeoSISPVSums1097
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut
open ATG.GeoSISPVArithmetic1096 ATG.GeoSISVerifier1096
open ATG.GeoSISPack1095 ATG.GeoSISLift1095 ATG.GeoSISWord1095
open ATG.GeoSISMarkedTotal1096
noncomputable section
set_option maxHeartbeats 4000000

theorem chooseTerm_exact {n : Nat} (s a b : Term n) (x : Args n) :
    evalTerm (chooseT s a b) x=if evalTerm s x=0 then evalTerm b x else evalTerm a x := by
  unfold chooseT
  change evalCode chooseCode (fun j=>evalTerm (![s,a,b] j) x)=_
  rw [eval_vec3,choose_exact]

theorem leTerm_exact {n : Nat} (a b : Term n) (x : Args n) :
    evalTerm (leT a b) x=if evalTerm a x≤evalTerm b x then 1 else 0 := by
  unfold leT
  change evalCode leCode (fun j=>evalTerm (![a,b] j) x)=_
  rw [eval_vec2,le_exact]

theorem eval_vec5 {n:Nat}(x:Args n)(a b c d e:Term n):
    (fun j=>evalTerm (![a,b,c,d,e] j) x)= ![evalTerm a x,evalTerm b x,evalTerm c x,evalTerm d x,evalTerm e x]:=by
  funext j; fin_cases j <;> rfl

theorem eval_vec6 {n:Nat}(x:Args n)(a b c d e f:Term n):
    (fun j=>evalTerm (![a,b,c,d,e,f] j) x)= ![evalTerm a x,evalTerm b x,evalTerm c x,evalTerm d x,evalTerm e x,evalTerm f x]:=by
  funext j; fin_cases j <;> rfl

def readT {n:Nat}(q cols a r i:Term n):Term n:=.app cellCode ![q,cols,a,r,i]

theorem readTerm_exact {n:Nat}(q cols a r i:Term n)(x:Args n)(hq:evalTerm q x≠0):
    evalTerm (readT q cols a r i) x=readCell (evalTerm q x) (evalTerm cols x)
      (evalTerm a x) (evalTerm r x) (evalTerm i x):=by
  unfold readT
  change evalCode cellCode (fun j=>evalTerm (![q,cols,a,r,i] j) x)=_
  rw [eval_vec5,cell_exact _ _ _ _ _ hq]

def dimT {n:Nat}(m:Term n):Term n:=add (mul (succ two) m) one
def ziT {n:Nat}(i:Term n):Term n:=succ i
def uiT {n:Nat}(m i:Term n):Term n:=add (succ (mul two m)) i

theorem dimTerm_exact {n:Nat}(m:Term n)(x:Args n):
    evalTerm (dimT m) x=dim (evalTerm m x):=by
  rfl
theorem ziTerm_exact {n:Nat}(i:Term n)(x:Args n):
    evalTerm (ziT i) x=zi (evalTerm i x):=by
  change evalTerm i x+1=1+evalTerm i x
  omega
theorem uiTerm_exact {n:Nat}(m i:Term n)(x:Args n):
    evalTerm (uiT m i) x=ui (evalTerm m x) (evalTerm i x):=by
  change 2*evalTerm m x+1+evalTerm i x=1+2*evalTerm m x+evalTerm i x
  omega

/-- Summands receive (index,q,m,marked-input,rank-word,row-index). -/
def rowSummand : Code 6 := .compose
  (mul (readT (.var 1) (.var 2) (.var 3) (.var 5) (.var 0))
    (readT (.var 1) (dimT (.var 2)) (.var 4) z (ziT (.var 0))))

def nonzeroSummand : Code 6 := .compose
  (readT (.var 1) (dimT (.var 2)) (.var 4) (ziT (.var 0)) (uiT (.var 2) (.var 0)))

theorem rowSummand_exact (i q m a w r:Nat)(hq:q≠0):
    evalCode rowSummand (push i ![q,m,a,w,r]) =
      readCell q m a r i * readCell q (dim m) w 0 (zi i) := by
  change evalTerm (readT (.var 1) (.var 2) (.var 3) (.var 5) (.var 0)) (push i ![q,m,a,w,r]) *
    evalTerm (readT (.var 1) (dimT (.var 2)) (.var 4) z (ziT (.var 0))) (push i ![q,m,a,w,r])=_
  have hq' : evalTerm (.var 1) (push i ![q,m,a,w,r])≠0 := hq
  rw [readTerm_exact _ _ _ _ _ _ hq',readTerm_exact _ _ _ _ _ _ hq',dimTerm_exact,ziTerm_exact]
  rfl

theorem nonzeroSummand_exact (i q m a w r:Nat)(hq:q≠0):
    evalCode nonzeroSummand (push i ![q,m,a,w,r]) =
      readCell q (dim m) w (zi i) (ui m i) := by
  change evalTerm (readT (.var 1) (dimT (.var 2)) (.var 4) (ziT (.var 0)) (uiT (.var 2) (.var 0))) (push i ![q,m,a,w,r])=_
  have hq' : evalTerm (.var 1) (push i ![q,m,a,w,r])≠0 := hq
  rw [readTerm_exact _ _ _ _ _ _ hq',dimTerm_exact,ziTerm_exact,uiTerm_exact]
  rfl

/-- One step for (accumulator,index,q,m,a,w,r).
    After index m the accumulator freezes. q=0 always yields zero. -/
def sumStep (f:Code 6):Code 7:=.compose
  (chooseT (.var 2)
    (chooseT (leT (succ (.var 1)) (.var 3))
      (modT (add (.var 0) (.app f (fun j=>.var j.succ))) (.var 2))
      (.var 0)) z)

def sumBase : Code 5 := .compose z
def sumBound : Code 6 := .compose (.var 1)
def sumLoop (f:Code 6):Code 6:=iterCode sumBase (sumStep f) sumBound

theorem sumStep_exact (f:Code 6)(s j q m a w r:Nat):
    evalCode (sumStep f) (stepArgs s j ![q,m,a,w,r]) =
      if q=0 then 0 else if j<m then
        (s+evalCode f (push j ![q,m,a,w,r]))%q else s:=by
  unfold sumStep
  change evalTerm (chooseT (.var 2)
    (chooseT (leT (succ (.var 1)) (.var 3))
      (modT (add (.var 0) (.app f (fun j=>.var j.succ))) (.var 2))
      (.var 0)) z) (stepArgs s j ![q,m,a,w,r])=_
  rw [chooseTerm_exact,chooseTerm_exact,leTerm_exact,modTerm_exact]
  change (if q=0 then 0 else if (if j+1≤m then 1 else 0)=0 then s else
    (s+evalCode f (push j ![q,m,a,w,r]))%q)=_
  by_cases h:j<m <;> simp [show j+1≤m ↔ j<m by omega,h]

theorem sumStage_exact (f:Code 6)(q m a w r k:Nat):
    stage sumBase (sumStep f) ![q,m,a,w,r] k =
      if q=0 then 0 else
        sumN (min k m) (fun i=>evalCode f (push i ![q,m,a,w,r]))%q:=by
  induction k with
  | zero => simp [stage,sumBase,evalCode,evalTerm,z,sumN]
  | succ k ih =>
    rw [stage,sumStep_exact,ih]
    by_cases hq:q=0
    · simp [hq]
    · simp only [hq,if_false]
      by_cases hk:k<m
      · rw [if_pos hk,Nat.min_eq_left (by omega : k≤m),Nat.min_eq_left (by omega : k+1≤m),sumN,Nat.mod_add_mod]
      · rw [if_neg hk,Nat.min_eq_right (by omega : m≤k),Nat.min_eq_right (by omega : m≤k+1)]

theorem sumLoop_exact (f:Code 6)(c q m a w r:Nat):
    evalCode (sumLoop f) (push c ![q,m,a,w,r]) =
      if q=0 then 0 else
        sumN (min c.size m) (fun i=>evalCode f (push i ![q,m,a,w,r]))%q:=by
  have hb : ∀ d:Nat,stage sumBase (sumStep f) ![q,m,a,w,r] d.size≤evalCode sumBound (push d ![q,m,a,w,r]):=by
    intro d
    rw [sumStage_exact]
    change (if q=0 then 0 else sumN (min d.size m) (fun i=>evalCode f (push i ![q,m,a,w,r]))%q)≤q
    by_cases hq:q=0
    · simp [hq]
    · rw [if_neg hq]
      exact Nat.le_of_lt (Nat.mod_lt _ (by omega))
  rw [sumLoop,iter_eval _ _ _ _ hb,sumStage_exact]

/-- Formed five-argument row checker sum on the actual marked input clock. -/
def rowCode : Code 5 := .compose (.app (sumLoop rowSummand)
    ![.var 2,.var 0,.var 1,.var 2,.var 3,.var 4])

/-- Formed four-argument nonzero checker sum; the unused row is zero. -/
def nonzeroCode : Code 4 := .compose (.app (sumLoop nonzeroSummand)
    ![.var 2,.var 0,.var 1,.var 2,.var 3,z])

theorem rowCode_partial_exact (q m a w r:Nat) :
    evalCode rowCode ![q,m,a,w,r]=
      if q=0 then 0 else
        sumN (min a.size m) (fun i=>readCell q m a r i*readCell q (dim m) w 0 (zi i))%q:=by
  unfold rowCode
  change evalCode (sumLoop rowSummand) (fun j=>evalTerm (![.var 2,.var 0,.var 1,.var 2,.var 3,.var 4] j) ![q,m,a,w,r])=_
  rw [eval_vec6]
  have he : (![a,q,m,a,w,r]:Args 6)=push a ![q,m,a,w,r]:=by funext j; fin_cases j <;> rfl
  change evalCode (sumLoop rowSummand) ![a,q,m,a,w,r]=_
  rw [he,sumLoop_exact]
  by_cases hq:q=0
  · simp [hq]
  · simp only [hq,if_false]
    rw [sum_congr (fun i _=>rowSummand_exact i q m a w r hq)]

theorem nonzeroCode_partial_exact (q m a w:Nat) :
    evalCode nonzeroCode ![q,m,a,w]=
      if q=0 then 0 else
        sumN (min a.size m) (fun i=>readCell q (dim m) w (zi i) (ui m i))%q:=by
  unfold nonzeroCode
  change evalCode (sumLoop nonzeroSummand) (fun j=>evalTerm (![.var 2,.var 0,.var 1,.var 2,.var 3,z] j) ![q,m,a,w])=_
  rw [eval_vec6]
  have he : (![a,q,m,a,w,0]:Args 6)=push a ![q,m,a,w,0]:=by funext j; fin_cases j <;> rfl
  change evalCode (sumLoop nonzeroSummand) ![a,q,m,a,w,0]=_
  rw [he,sumLoop_exact]
  by_cases hq:q=0
  · simp [hq]
  · simp only [hq,if_false]
    rw [sum_congr (fun i _=>nonzeroSummand_exact i q m a w 0 hq)]

theorem rowCode_exact (q m a w r:Nat) (hq:q≠0) (hm:m≤a.size):
    evalCode rowCode ![q,m,a,w,r]=
      weighted m (readCell q m a r) (fun i=>readWord q m w 0 (zi i))%q:=by
  rw [rowCode_partial_exact,if_neg hq,Nat.min_eq_right hm]
  unfold weighted
  rw [sum_congr (fun i hi=>congrArg (fun v=>readCell q m a r i*v)
    (readWord_cell q m w 0 (zi i) (by simp [dim]) (by simp [dim,zi]; omega)).symm)]

theorem nonzeroCode_exact (q m a w:Nat) (hq:q≠0) (hm:m≤a.size):
    evalCode nonzeroCode ![q,m,a,w]=sumN m (fun i=>readWord q m w (zi i) (ui m i))%q:=by
  rw [nonzeroCode_partial_exact,if_neg hq,Nat.min_eq_right hm]
  rw [sum_congr (fun i hi=>(readWord_cell q m w (zi i) (ui m i)
    (by simp [dim,zi]; omega) (by simp [dim,ui]; omega)).symm)]

theorem rowCode_legal_exact {q n m a w r:Nat} (h:markedInputSem q n m a):
    evalCode rowCode ![q,m,a,w,r]=
      weighted m (readCell q m a r) (fun i=>readWord q m w 0 (zi i))%q:=by
  have hm := (legal_dimensions h).2.1
  rw [sizeNat_eq_size] at hm
  exact rowCode_exact _ _ _ _ _ (by have := h.1; omega) hm

theorem nonzeroCode_legal_exact {q n m a w:Nat} (h:markedInputSem q n m a):
    evalCode nonzeroCode ![q,m,a,w]=sumN m (fun i=>readWord q m w (zi i) (ui m i))%q:=by
  have hm := (legal_dimensions h).2.1
  rw [sizeNat_eq_size] at hm
  exact nonzeroCode_exact _ _ _ _ (by have := h.1; omega) hm

#print axioms rowCode_partial_exact
#print axioms nonzeroCode_partial_exact
#print axioms rowCode_legal_exact
#print axioms nonzeroCode_legal_exact

end
end ATG.GeoSISPVSums1097
