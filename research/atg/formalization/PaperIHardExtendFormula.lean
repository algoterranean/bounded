import PaperIHardExtendRelation

/-! The actual successor comprehension, using only old-language bounded
syntax and the previous trace plus raw legal hard code. -/
namespace PaperI.HardNative
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof
open ATG.TwoSorted
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def exQ := free 1
def exB := free 2
def exN := free 3
def exT := free 4
def exR := mul (add exQ (numeral 2)) exB
def exStride (t : E) := add (add (add exQ (numeral 2)) (add exN (numeral 2))) (mul (numeral 8) (succ t))
def exBase (t i : E) := add exR (mul i (exStride t))
def exOldState (i c : E) := bit (add (exBase exT i) c) 1
def exRuleAddr (a v : E) := add (succ exQ) (mul (add (mul (numeral 36) a) (mul (numeral 9) v)) (add exB (numeral 12)))
def exNext (c : E) : P :=
  existsN (succ exQ) fun a=>and (exOldState exT a)
    (NativeFormula.or (and (le exQ a) (eq c a))
      (and (lt a exQ) (existsN one fun v=>and
        (NativeFormula.or (and (eq v zero) (eq exT zero)) (and (eq v one) (not (eq exT zero))))
        (all exB fun j=>imp (lt j exB) (NativeFormula.iff (bit (add (exRuleAddr a v) j) 0)
          (bit (add (mul c exB) j) 1))))))
def exState (i c : E) : P :=
  NativeFormula.or (and (le i exT) (exOldState i c)) (and (eq i (succ exT)) (exNext c))
def exHeadBase := add (add exQ (numeral 2)) (add exN (numeral 2))
def exRow (i z : E) : P :=
  NativeFormula.or (and (le z (succ exQ)) (exState i z))
    (NativeFormula.or (existsN exN fun h=>and (eq z (add (add exQ (numeral 2)) h))
      (NativeFormula.or (and (le i exN) (eq h i)) (and (le exN i) (eq h exN))))
      (NativeFormula.or (eq z exHeadBase)
        (NativeFormula.or (eq z (add exHeadBase (add exT (numeral 2))))
          (eq z (add exHeadBase (mul (numeral 6) (add exT (numeral 2))))))))
def hardExtendBody : Formula :=
  let x := free 0
  (NativeFormula.or (and (lt x exR) (bit x 1))
    (NativeFormula.or (existsN (succ exT) fun i=>existsN (exStride (succ exT)) fun z=>
      and (lt z (exStride (succ exT)))
        (and (eq x (add (exBase (succ exT) i) z)) (exRow i z)))
      (eq x (exBase (succ exT) (add exT (numeral 2)))))) 0

def exNums (q b n t : Nat) : NEnv listModel := fun i=>if i=0 then q else if i=1 then b else if i=2 then n else if i=3 then t else (0:Nat)
def exStrs (E W : Bits) : SEnv listModel := fun i=>if i=0 then E else if i=1 then W else []

theorem hardExtendBody_standard (q b n t x : Nat) (E W : Bits) :
    Eval listModel (push x (exNums q b n t)) (exStrs E W) hardExtendBody↔hardExtendBit q b n t E W x := by
  simp only [hardExtendBody,exRow,exState,exNext,exOldState,exRuleAddr,exHeadBase,exBase,exStride,exR,exQ,exB,exN,exT,
    NativeFormula.or,NativeFormula.and,NativeFormula.not,NativeFormula.iff,imp,all,existsN,le,lt,eq,bit,free,succ,add,mul,numeral,zero,one,
    Eval,evalTerm,push,exNums,exStrs,listModel,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    ←Nat.lt_iff_le_and_ne]
  change ((x≤(q+2)*b∧x≠(q+2)*b)∧bitAt W x) ∨
    (∃ i≤t+1,∃ z≤hardStride q n (t+1),(z≤hardStride q n (t+1)∧z≠hardStride q n (t+1))∧
      x=hardBase q b n (t+1) i+z∧
      ((z≤q+1∧((i≤t∧hardStateRead q b n t W i z)∨
        (i=t+1∧∃ a≤q+1,hardStateRead q b n t W t a∧
          ((q≤a∧z=a)∨((a≤q∧a≠q)∧
            ∃ v≤1,((v=0∧t=0)∨(v=1∧t≠0))∧∀ j≤b,(j≤b∧j≠b)→
              ((bitAt E (q+1+(36*a+9*v)*(b+12)+j)→bitAt W (z*b+j))∧
              (bitAt W (z*b+j)→bitAt E (q+1+(36*a+9*v)*(b+12)+j))))))))∨
        (∃ h≤n,z=q+2+h∧((i≤n∧h=i)∨(n ≤ i∧h=n)))∨
        z=q+2+(n+2)∨z=q+2+(n+2)+(t+2)∨z=q+2+(n+2)+6*(t+2)))∨
    x=hardBase q b n (t+1) (t+2) ↔ hardExtendBit q b n t E W x
  simp only [←Nat.lt_iff_le_and_ne]
  -- The only additional quantified value is the scanned input symbol,
  -- uniquely 0 at time zero and 1 thereafter.
  have h (c a : Nat) :
      (∃ v≤1,((v=0∧t=0)∨(v=1∧t≠0))∧
        ∀ j≤b,j<b→((E.getD (q+1+(36*a+9*v)*(b+12)+j) false=true→
          W.getD (c*b+j) false=true)∧(W.getD (c*b+j) false=true→E.getD (q+1+(36*a+9*v)*(b+12)+j) false=true)))↔
      (∀ j<b,E.getD (q+1+(36*a+9*(if t=0 then 0 else 1))*(b+12)+j) false=true↔W.getD (c*b+j) false=true) := by
    by_cases ht:t=0
    · subst t
      simp
      constructor
      · intro h j hj; exact Bool.eq_iff_iff.mpr (Iff.intro (h j hj.le hj).1 (h j hj.le hj).2)
      · intro h j hj hlt; exact ⟨(Bool.eq_iff_iff.mp (h j hlt)).mp,(Bool.eq_iff_iff.mp (h j hlt)).mpr⟩
    · simp [ht]
      constructor
      · intro h j hj; exact Bool.eq_iff_iff.mpr (Iff.intro (h j hj.le hj).1 (h j hj.le hj).2)
      · intro h j hj hlt; exact ⟨(Bool.eq_iff_iff.mp (h j hlt)).mp,(Bool.eq_iff_iff.mp (h j hlt)).mpr⟩
  have hh (c a : Nat) := h c a
  change ∀ c a : Nat, (∃ v≤1,((v=0∧t=0)∨(v=1∧t≠0))∧
      ∀ j≤b,j<b→((bitAt E (q+1+(36*a+9*v)*(b+12)+j)→bitAt W (c*b+j))∧
        (bitAt W (c*b+j)→bitAt E (q+1+(36*a+9*v)*(b+12)+j))))↔
    (∀ j<b,bitAt E (q+1+(36*a+9*(if t=0 then 0 else 1))*(b+12)+j)↔bitAt W (c*b+j)) at h
  simp_rw [h]
  unfold hardExtendBit hardNewRowBit hardNewState hardNewInput hardNextRead
  apply or_congr Iff.rfl
  apply or_congr _ Iff.rfl
  apply exists_congr;intro i
  apply and_congr Iff.rfl
  apply exists_congr;intro z
  constructor
  · rintro ⟨_,hz,h⟩;exact ⟨hz,h⟩
  · rintro ⟨hz,h⟩;exact ⟨hz.le,hz,h⟩

#print axioms hardExtendBody_standard
end
end PaperI.HardNative
