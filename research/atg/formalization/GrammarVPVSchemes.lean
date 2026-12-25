import GrammarVPVNamed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Standard operation realizations for CN Sections 5.6 and 8.1.
Each formation constructor supplies the actual semantic function and
a checked output-value/length bound. -/
namespace ATG.GrammarVPVSchemes
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev Env {k : Nat} (arg : Fin k→Ty) := (j : Fin k)→Car (arg j)
def budget {k : Nat} {arg : Fin k→Ty} (x : Env arg) : Nat := 2+∑ j,size (arg j) (x j)
theorem budget_ge {k : Nat} {arg : Fin k→Ty} (x : Env arg) : 2≤budget x := by
  unfold budget; omega
theorem budget_coord {k : Nat} {arg : Fin k→Ty} (x : Env arg) (j : Fin k) :
    size (arg j) (x j)≤budget x := by
  unfold budget
  have h := Finset.single_le_sum (f:=fun j=>size (arg j) (x j))
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  exact h.trans (Nat.le_add_left _ _)

def bconst (c : Nat) (k : Nat) (arg : Fin k→Ty) : Op k arg Ty.num where
  run _ := c
  exponent := c
  bound x := by
    change c≤budget x^c
    have h := budget_ge x
    induction c with
    | zero => simp
    | succ c ih =>
      rw [pow_succ]
      have hpos : 1≤budget x^c := Nat.one_le_pow _ _ (by omega)
      nlinarith

def badd {k : Nat} {arg : Fin k→Ty} (f g : Op k arg Ty.num) : Op k arg Ty.num where
  run x := (f.run x : Nat)+(g.run x : Nat)
  exponent := max f.exponent g.exponent+1
  bound x := by
    let b:=budget x
    have hb : 2≤b := budget_ge x
    change (f.run x : Nat)+(g.run x : Nat)≤ b^(max f.exponent g.exponent+1)
    have hf : (f.run x : Nat)≤b^max f.exponent g.exponent :=
      (f.bound x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
    have hg : (g.run x : Nat)≤b^max f.exponent g.exponent :=
      (g.bound x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
    rw [pow_succ]
    have hh := Nat.mul_le_mul_left (b^max f.exponent g.exponent) hb
    exact (Nat.add_le_add hf hg).trans (by simpa [Nat.mul_succ,Nat.mul_one] using hh)

def bmul {k : Nat} {arg : Fin k→Ty} (f g : Op k arg Ty.num) : Op k arg Ty.num where
  run x := (f.run x : Nat)*(g.run x : Nat)
  exponent := f.exponent+g.exponent
  bound x := by
    change (f.run x : Nat)*(g.run x : Nat)≤ budget x^(f.exponent+g.exponent)
    rw [pow_add]
    exact Nat.mul_le_mul (f.bound x) (g.bound x)

def bvar {k : Nat} {arg : Fin k→Ty} (j : Fin k) : Op k arg Ty.num where
  run x := size (arg j) (x j)
  exponent := 1
  bound x := by simpa [size,budget] using budget_coord x j

/-- The literal old numeric bound syntax: zero, one, unary number
variables or string lengths, sum and product. bvar realizes exactly
the number value or the string length, depending on the sort. -/
inductive Base {k : Nat} (arg : Fin k→Ty) where
  | zero | one | sizeVar (j : Fin k)
  | add (a b : Base arg) | mul (a b : Base arg)

def Base.op {k : Nat} {arg : Fin k→Ty} : Base arg → Op k arg Ty.num
  | .zero => bconst 0 k arg
  | .one => bconst 1 k arg
  | .sizeVar j => bvar j
  | .add a b => badd a.op b.op
  | .mul a b => bmul a.op b.op

/-- Actual canonical standard string of bits p(0),...,p(t−1). -/
def bits (t : Nat) (p : Nat→Prop) : Str :=
  ⟨trim (List.ofFn fun j : Fin t=>decide (p j.val)),trim_canon _⟩

theorem bits_length (t : Nat) (p : Nat→Prop) : (bits t p).val.length≤t := by
  unfold bits
  simpa using trim_length (List.ofFn fun j : Fin t=>decide (p j.val))

theorem bits_spec (t z : Nat) (p : Nat→Prop) :
    rawBit z (bits t p).val ↔ z<t ∧ p z := by
  unfold bits
  rw [trim_bit]
  by_cases h : z<t
  · have hz : z<(List.ofFn fun j : Fin t=>decide (p j.val)).length := by simpa
    simp [rawBit,h]
  · have hz : (List.ofFn fun j : Fin t=>decide (p j.val)).length≤z := by simpa using Nat.le_of_not_gt h
    simp [rawBit,h]

/-- Equation (5.37), for every supplied prior open formula predicate. -/
def comp {k : Nat} {arg : Fin k→Ty} (p : Nat→Env arg→Prop) (t : Op k arg Ty.num) :
    Op k arg Ty.str where
  run x := bits (t.run x) (fun z=>p z x)
  exponent := t.exponent
  bound x := (bits_length _ _).trans (t.bound x)

theorem eq537 {k : Nat} {arg : Fin k→Ty} (p : Nat→Env arg→Prop)
    (t : Op k arg Ty.num) (x : Env arg) (z : Nat) :
    rawBit z ((comp p t).run x).val ↔ z<(t.run x : Nat) ∧ p z x :=
  bits_spec (t.run x) z (fun v=>p v x)

def minWitness (t : Nat) (p : Nat→Prop) : ∃ z : Nat, z=t ∨ (z<t ∧ p z) :=
  ⟨t,Or.inl rfl⟩
def least (t : Nat) (p : Nat→Prop) : Nat :=
  Nat.find (minWitness t p)

theorem least_le (t : Nat) (p : Nat→Prop) : least t p≤t :=
  Nat.find_min' (minWitness t p) (Or.inl rfl)

theorem least_spec (t : Nat) (p : Nat→Prop) (v : Nat) :
    least t p≤t ∧ (least t p<t→p (least t p)) ∧ (v<least t p→¬p v) := by
  refine ⟨least_le _ _,?_,?_⟩
  · intro h
    rcases Nat.find_spec (minWitness t p) with he|he
    · change least t p=t at he; omega
    · exact he.2
  · intro h hv
    have hp : v<t := h.trans_le (least_le _ _)
    exact (Nat.find_min (minWitness t p) h) (Or.inr ⟨hp,hv⟩)

/-- Equation (5.38), for every supplied prior open formula predicate. -/
def boundedMin {k : Nat} {arg : Fin k→Ty} (p : Nat→Env arg→Prop) (t : Op k arg Ty.num) :
    Op k arg Ty.num where
  run x := least (t.run x) (fun z=>p z x)
  exponent := t.exponent
  bound x := (least_le (t.run x) (fun z=>p z x)).trans (t.bound x)

theorem eq538 {k : Nat} {arg : Fin k→Ty} (p : Nat→Env arg→Prop)
    (t : Op k arg Ty.num) (x : Env arg) (v : Nat) :
    let m : Nat := (boundedMin p t).run x
    m≤(t.run x : Nat) ∧ (m<(t.run x : Nat)→p m x) ∧ (v<m→¬p v x) :=
  least_spec (t.run x) (fun z=>p z x) v

/-- (5.39) predecessor function, with checked output bound. -/
def pd : Op 1 (fun _=>Ty.num) Ty.num where
  run x := (x 0 : Nat)-1
  exponent := 1
  bound x := by
    have h:=budget_coord x 0
    change (x 0 : Nat)-1≤budget x^1
    change (x 0 : Nat)≤budget x at h
    simp only [pow_one]
    exact (Nat.sub_le _ _).trans h

theorem eq539_zero : pd.run ![(0:Nat)]=(0:Nat) := rfl
theorem eq539_succ (x : Nat) (h : x≠0) : (pd.run ![x] : Nat)+1=x := by
  change x-1+1=x; omega

/-- (5.40) actual least unequal bit below the first string length. -/
def fSE : Op 2 (fun _=>Ty.str) Ty.num :=
  boundedMin (fun z x=>¬(rawBit z (x 0).val↔rawBit z (x 1).val)) (bvar 0)
theorem eq540 (X Y : Str) (z : Nat) :
    let m : Nat := fSE.run ![X,Y]
    m≤X.val.length ∧ (m<X.val.length→¬(rawBit m X.val↔rawBit m Y.val)) ∧
      (z<m→(rawBit z X.val↔rawBit z Y.val)) := by
  have h:= eq538 (fun z (x : Env (fun _ : Fin 2=>Ty.str))=>¬(rawBit z (x 0).val↔rawBit z (x 1).val)) (bvar 0) ![X,Y] z
  refine ⟨h.1,h.2.1,?_⟩
  intro hz
  exact Classical.not_not.mp (h.2.2 hz)

theorem eq541 (X Y : Str) (h : X.val.length=Y.val.length)
    (hm : (fSE.run ![X,Y] : Nat)=X.val.length) : X=Y := by
  apply Subtype.ext
  apply canon_ext X.property Y.property
  intro z
  by_cases hz : z<X.val.length
  · exact (eq540 X Y z).2.2 (hm.symm ▸ hz)
  · constructor
    · intro hb; exact (hz (rawBit_lt hb)).elim
    · intro hb; have he:=rawBit_lt hb; omega

/-- Standard CN truncation at a numeric length bound. -/
def truncate (s : Str) (t : Nat) : Str :=
  ⟨trim (s.val.take t),trim_canon _⟩

theorem truncate_length (s : Str) (t : Nat) :
    (truncate s t).val.length≤t := by
  have h := trim_length (s.val.take t)
  simpa [truncate,List.length_take] using h.trans (by simp)

def prepend {k : Nat} (arg : Fin k→Ty) : Fin (k+1)→Ty := Fin.cases Ty.num arg
def extend {k : Nat} {arg : Fin k→Ty} (y : Nat) (x : Env arg) : Env (prepend arg) :=
  fun j=>Fin.cases (motive:=fun j=>Car (prepend arg j)) y x j

def tail {k : Nat} {arg : Fin k→Ty} (x : Env (prepend arg)) : Env arg := fun j=>x j.succ

theorem extend_budget {k : Nat} {arg : Fin k→Ty} (y : Nat) (x : Env arg) :
    budget (extend y x)=y+budget x := by
  unfold budget
  rw [Fin.sum_univ_succ]
  change 2+(y+∑ j,size (arg j) (x j))=y+(2+∑ j,size (arg j) (x j))
  omega

theorem extend_tail {k : Nat} {arg : Fin k→Ty} (x : Env (prepend arg)) :
    extend (x 0) (tail x)=x := by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j <;> rfl

/-- Exact standard limited recursion, (8.1),(8.2); H is a previously
formed function and t the original base numeric bound. -/
def recurse {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Nat→Env arg→Str→Str) (t : Op (k+1) (prepend arg) Ty.num)
    (x : Env arg) : Nat→Str
  | 0 => g.run x
  | y+1 => truncate (h y x (recurse g h t x y)) (t.run (extend y x))

theorem recurse_bound {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Nat→Env arg→Str→Str) (t : Op (k+1) (prepend arg) Ty.num)
    (x : Env arg) (y : Nat) :
    (recurse g h t x y).val.length≤ (budget (extend y x))^(max g.exponent t.exponent) := by
  have hb : 2≤budget x := budget_ge _
  cases y with
  | zero =>
    rw [recurse,extend_budget]
    simp only [Nat.zero_add]
    exact (g.bound x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  | succ y =>
    rw [recurse]
    have hh : (truncate (h y x (recurse g h t x y)) (t.run (extend y x))).val.length≤
        budget (extend y x)^t.exponent := (truncate_length _ _).trans (t.bound _)
    rw [extend_budget] at hh ⊢
    exact hh.trans (Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))

def recOp {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Nat→Env arg→Str→Str) (t : Op (k+1) (prepend arg) Ty.num) :
    Op (k+1) (prepend arg) Ty.str where
  run x := recurse g h t (tail x) (x 0)
  exponent := max g.exponent t.exponent
  bound x := by
    have hh:=recurse_bound g h t (tail x) (x 0)
    rwa [extend_tail] at hh

theorem eq81 {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Nat→Env arg→Str→Str) (t : Op (k+1) (prepend arg) Ty.num) (x : Env arg) :
    (recOp g h t).run (extend 0 x)=g.run x := rfl

theorem eq82 {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Nat→Env arg→Str→Str) (t : Op (k+1) (prepend arg) Ty.num) (x : Env arg) (y : Nat) :
    (recOp g h t).run (extend (y+1) x)=
      truncate (h y x ((recOp g h t).run (extend y x))) (t.run (extend y x)) := rfl

#print axioms budget_ge
#print axioms budget_coord
#print axioms bits_length
#print axioms bits_spec
#print axioms eq537
#print axioms least_le
#print axioms least_spec
#print axioms eq538
#print axioms eq539_zero
#print axioms eq539_succ
#print axioms eq540
#print axioms eq541
#print axioms truncate_length
#print axioms extend_budget
#print axioms extend_tail
#print axioms recurse_bound
#print axioms eq81
#print axioms eq82
end
end ATG.GrammarVPVSchemes
