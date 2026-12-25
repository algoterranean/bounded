import PaperIMFVNamedLabels

/-! Source and reverse evaluation follow actual three-level branch digits
of a single heap path. No sibling subtree evaluation is used. -/
namespace PaperI.MFV
open PaperI.Native
noncomputable section
set_option maxHeartbeats 2000000

def pairDigit (v i : Nat) : Nat := v/2^(3*i+1)%4
def sideDigit (v i : Nat) : Nat := v/2^(3*i)%4%2
def nextResidue (q k r s : Nat) : Nat := if s=0 then r else (k+q-r)%q

theorem pairDigit_bound (v i : Nat) : pairDigit v i<4 := Nat.mod_lt _ (by decide)
theorem sideDigit_bound (v i : Nat) : sideDigit v i<2 := Nat.mod_lt _ (by decide)

theorem pairDigit_suffix (p r : List Bool) (i : Nat) (hi:3*(i+1)≤r.length) :
    pairDigit (heapAddr (p++r)) i=pairDigit (heapAddr r) i := by
  exact heapAddr_suffix_digit p r _ (by omega)

theorem sideDigit_suffix (p r : List Bool) (i : Nat) (hi:3*(i+1)≤r.length) :
    sideDigit (heapAddr (p++r)) i=sideDigit (heapAddr r) i := by
  unfold sideDigit
  rw [heapAddr_suffix_digit p r _ (by omega)]

theorem pairDigit_high (a b c : Bool) (p : List Bool) (h : Nat) (hp:p.length=3*h) :
    pairDigit (heapAddr ([a,b,c]++p)) h=branchNum a b := by
  unfold pairDigit
  rw [←hp,pow_succ,←Nat.div_div_eq_div_mul,heapAddr_quotient]
  cases a <;> cases b <;> cases c <;> decide

theorem sideDigit_high (a b c : Bool) (p : List Bool) (h : Nat) (hp:p.length=3*h) :
    sideDigit (heapAddr ([a,b,c]++p)) h=(if c then 1 else 0) := by
  unfold sideDigit
  rw [←hp,heapAddr_quotient]
  cases a <;> cases b <;> cases c <;> decide

def legalWalk (q v h : Nat) : Prop := ∀ i<h,pairDigit v i<q

def walkIndex (v : Nat) : Nat→Nat
  | 0=>0
  | h+1=>sideDigit v h*2^h+walkIndex v h

def walkResidue (q v : Nat) : Nat→Nat→Nat
  | 0,k=>k
  | h+1,k=>walkResidue q v h (nextResidue q k (pairDigit v h) (sideDigit v h))

theorem walkIndex_bound (v h : Nat) : walkIndex v h<2^h := by
  induction h with
  | zero=>simp [walkIndex]
  | succ h ih=>
    rw [walkIndex,pow_succ]
    have hs:=sideDigit_bound v h
    have hs':sideDigit v h=0∨sideDigit v h=1 := by omega
    rcases hs' with hh|hh <;> rw [hh] <;> simp <;> omega

theorem walkIndex_digit (v h i : Nat) (hi:i<h) :
    walkIndex v h/2^i%2=sideDigit v i := by
  induction h with
  | zero=>omega
  | succ h ih=>
    by_cases he:i=h
    · subst i
      rw [walkIndex,Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos h),Nat.div_eq_of_lt (walkIndex_bound v h), Nat.add_zero,
        Nat.mod_eq_of_lt (sideDigit_bound v h)]
    · have hi':i<h := by omega
      have he':h=i+1+(h-i-1) := by omega
      have hh:2^h=2^i*2*2^(h-i-1) := by
        calc
          _=2^(i+1+(h-i-1)) := congrArg (fun x:Nat=>2^x) he'
          _=_ := by rw [pow_add,pow_succ]
      rw [walkIndex,hh,show sideDigit v h*(2^i*2*2^(h-i-1))=2^i*(2*(sideDigit v h*2^(h-i-1))) by ring,
        Nat.mul_add_div (Nat.two_pow_pos i),Nat.mul_add_mod]
      exact ih hi'

theorem walkIndex_congr (v w h : Nat) (hd:∀ i<h, sideDigit v i=sideDigit w i) :
    walkIndex v h=walkIndex w h := by
  induction h with
  | zero=>rfl
  | succ h ih=>rw [walkIndex,walkIndex,hd h (by omega),ih (fun i hi=>hd i (by omega))]

theorem walkResidue_congr (q v w h k : Nat)
    (hd:∀ i<h,pairDigit v i=pairDigit w i∧sideDigit v i=sideDigit w i) :
    walkResidue q v h k=walkResidue q w h k := by
  induction h generalizing k with
  | zero=>rfl
  | succ h ih=>
    rw [walkResidue,walkResidue,(hd h (by omega)).1,(hd h (by omega)).2]
    exact ih _ (fun i hi=>hd i (by omega))

theorem walkResidue_bound (q v h k : Nat) (hq:0<q) (hk:k<q) (hw:legalWalk q v h) :
    walkResidue q v h k<q := by
  induction h generalizing k with
  | zero=>exact hk
  | succ h ih=>
    rw [walkResidue]
    apply ih
    · unfold nextResidue
      split
      · exact hw h (by omega)
      · exact Nat.mod_lt _ hq
    · intro i hi;exact hw i (by omega)

theorem legalWalk_cons (q : Nat) (a b c : Bool) (p : List Bool) (h : Nat) (hp:p.length=3*h) :
    legalWalk q (heapAddr ([a,b,c]++p)) (h+1)↔
      branchNum a b<q∧legalWalk q (heapAddr p) h := by
  constructor
  · intro H
    refine ⟨?_,?_⟩
    · have hh:=H h (by omega)
      rwa [pairDigit_high a b c p h hp] at hh
    · intro i hi
      have hh:=H i (by omega)
      rwa [pairDigit_suffix _ p i (by omega)] at hh
  · rintro ⟨hr,H⟩ i hi
    by_cases he:i=h
    · subst i; rwa [pairDigit_high a b c p h hp]
    · rw [pairDigit_suffix _ p i (by omega)]
      exact H i (by omega)

theorem walkIndex_cons (a b c : Bool) (p : List Bool) (h : Nat) (hp:p.length=3*h) :
    walkIndex (heapAddr ([a,b,c]++p)) (h+1)=
      (if c then 2^h else 0)+walkIndex (heapAddr p) h := by
  rw [walkIndex,sideDigit_high a b c p h hp,walkIndex_congr _ (heapAddr p) h]
  · cases c <;> simp
  · intro i hi;exact sideDigit_suffix _ p i (by omega)

theorem walkResidue_cons (q k : Nat) (a b c : Bool) (p : List Bool) (h : Nat) (hp:p.length=3*h) :
    walkResidue q (heapAddr ([a,b,c]++p)) (h+1) k=
      walkResidue q (heapAddr p) h (if c then (k+q-branchNum a b)%q else branchNum a b) := by
  rw [walkResidue,pairDigit_high a b c p h hp,sideDigit_high a b c p h hp,
    walkResidue_congr q _ (heapAddr p) h]
  · cases c <;> simp [nextResidue]
  · intro i hi;exact ⟨pairDigit_suffix _ p i (by omega),sideDigit_suffix _ p i (by omega)⟩

#print axioms pairDigit_bound
#print axioms sideDigit_bound
#print axioms pairDigit_suffix
#print axioms sideDigit_suffix
#print axioms pairDigit_high
#print axioms sideDigit_high
#print axioms walkIndex_bound
#print axioms walkIndex_digit
#print axioms walkIndex_congr
#print axioms walkResidue_congr
#print axioms walkResidue_bound
#print axioms legalWalk_cons
#print axioms walkIndex_cons
#print axioms walkResidue_cons
end
end PaperI.MFV
