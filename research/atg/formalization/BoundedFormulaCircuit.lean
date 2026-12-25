import BoundedSelectorEval

/-! Literal unbounded-fanin circuit trees for bounded old-language
formulas, with numeric parameters and exact string lengths fixed.
Each `all`/`any` node is a finite gate with explicitly indexed wires.
This proves a uniform syntactic depth bound, not a variable-input size
bound or a modular/trace gate composition theorem. -/
namespace ATG.BoundedFormulaCircuit
open ATG.TwoSorted ATG.BoundedSelectorEval

inductive Gate : Type where
  | const : Bool → Gate
  | read : Nat → Nat → Gate
  | neg : Gate → Gate
  | all : (k : Nat) → (Fin k → Gate) → Gate
  | any : (k : Nat) → (Fin k → Gate) → Gate

def holds (X : Nat → Nat → Prop) : Gate → Prop
  | .const b => b = true
  | .read j i => X j i
  | .neg g => ¬ holds X g
  | .all _ f => ∀ j, holds X (f j)
  | .any _ f => ∃ j, holds X (f j)

def boundedDepth : Nat → Gate → Prop
  | 0, .const _ | 0, .read _ _ => True
  | 0, _ => False
  | _+1, .const _ | _+1, .read _ _ => True
  | n+1, .neg g => boundedDepth n g
  | n+1, .all _ f | n+1, .any _ f => ∀ i, boundedDepth n (f i)

theorem depth_mono (d : Nat) (g : Gate) :
    boundedDepth d g → boundedDepth (d+1) g := by
  induction d generalizing g with
  | zero =>
    cases g <;> simp [boundedDepth]
  | succ d ih =>
    cases g with
    | const | read => simp [boundedDepth]
    | neg g => exact ih g
    | all k f | any k f => intro h i; exact ih (f i) (h i)

theorem depth_le {d e : Nat} (h : d ≤ e) (g : Gate) :
    boundedDepth d g → boundedDepth e g := by
  induction e with
  | zero => 
    have he : d = 0 := by omega
    rw [he]
    exact id
  | succ e ih =>
    by_cases hd : d ≤ e
    · intro hg; exact depth_mono e g (ih hd hg)
    · have he : d = e+1 := by omega
      rw [he]
      exact id

def both (a b : Gate) : Gate := .all 2 fun i => if i.val=0 then a else b
def either (a b : Gate) : Gate := .any 2 fun i => if i.val=0 then a else b

theorem both_holds (X : Nat → Nat → Prop) (a b : Gate) :
    holds X (both a b) ↔ holds X a ∧ holds X b := by
  change (∀ i : Fin 2, holds X (if i.val=0 then a else b)) ↔ _
  constructor
  · intro h; exact ⟨by simpa using h ⟨0,by decide⟩,by simpa using h ⟨1,by decide⟩⟩
  · intro h i
    split
    · exact h.1
    · exact h.2

theorem either_holds (X : Nat → Nat → Prop) (a b : Gate) :
    holds X (either a b) ↔ holds X a ∨ holds X b := by
  change (∃ i : Fin 2, holds X (if i.val=0 then a else b)) ↔ _
  constructor
  · rintro ⟨i,h⟩; split at h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨⟨0,by decide⟩,by simpa using h⟩
    · exact ⟨⟨1,by decide⟩,by simpa using h⟩

def iffGate (a b : Gate) : Gate :=
  both (either (.neg a) b) (either (.neg b) a)

theorem iff_holds (X : Nat → Nat → Prop) (a b : Gate) :
    holds X (iffGate a b) ↔ (holds X a ↔ holds X b) := by
  simp [iffGate,both_holds,either_holds,holds]
  classical
  by_cases ha : holds X a <;> by_cases hb : holds X b <;> simp [ha,hb]

def tv (n len : Nat → Nat) : NTerm → Nat
  | .var i => n i
  | .zero => 0
  | .one => 1
  | .add a b => tv n len a + tv n len b
  | .mul a b => tv n len a * tv n len b
  | .length i => len i

theorem tv_correct (n : Nat → Nat) (s : Nat → List Bool) (t : NTerm) :
    tv n (fun j => (s j).length) t = tn n s t := by
  induction t with
  | var | zero | one | length => rfl
  | add a b ia ib => simp [tv,tn,ia,ib]
  | mul a b ia ib => simp [tv,tn,ia,ib]

def compile (n len : Nat → Nat) : Formula → Gate
  | .truth => .const true
  | .falsum => .const false
  | .eq a b => .const (tv n len a == tv n len b)
  | .le a b => .const (decide (tv n len a ≤ tv n len b))
  | .bit a j => .read j (tv n len a)
  | .strEq i j => both (.const (len i == len j))
      (.all (len i) (fun k => iffGate (.read i k.val) (.read j k.val)))
  | .not p => .neg (compile n len p)
  | .and p q => both (compile n len p) (compile n len q)
  | .or p q => either (compile n len p) (compile n len q)
  | .implies p q => either (.neg (compile n len p)) (compile n len q)
  | .allLE t p => .all (tv n len t+1) (fun i => compile (push i.val n) len p)
  | .someLE t p => .any (tv n len t+1) (fun i => compile (push i.val n) len p)

def bits (s : Nat → List Bool) (j i : Nat) : Prop := ((s j)[i]?).getD false = true

theorem bits_ext (s : Nat → List Bool) (i j : Nat)
    (h : (s i).length = (s j).length)
    (hb : ∀ k : Fin (s i).length, bits s i k ↔ bits s j k) : s i = s j := by
  apply List.ext_getElem h
  intro k h₁ h₂
  have hh := hb ⟨k,h₁⟩
  simp only [bits,List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,Option.getD_some] at hh
  cases ha : (s i)[k] <;> cases hb : (s j)[k] <;> simp_all

theorem compile_correct (p : Formula) : ∀ (n : Nat → Nat) (s : Nat → List Bool),
    holds (bits s) (compile n (fun j => (s j).length) p) ↔ Eval raw n s p := by
  induction p with
  | falsum | truth => intros; simp [compile,holds,Eval]
  | eq | le | bit => intros; simp [compile,holds,Eval,bits,tv_correct,tn_correct,raw]
  | strEq i j =>
    intro n s
    rw [compile,both_holds]
    change ((s i).length == (s j).length) = true ∧
      (∀ k : Fin (s i).length, holds (bits s) (iffGate (.read i k) (.read j k))) ↔ s i = s j
    simp only [beq_iff_eq,iff_holds,holds]
    exact ⟨fun h => bits_ext s i j h.1 h.2,fun h => by rw [h]; simp [bits,h]⟩
  | not p ih => intros; simp [compile,holds,Eval,ih]
  | and p q ip iq => intros; simp [compile,both_holds,Eval,ip,iq]
  | or p q ip iq => intros; simp [compile,either_holds,Eval,ip,iq]
  | implies p q ip iq =>
    intro n s
    simp only [compile,either_holds,holds,ip,iq,Eval]
    classical
    by_cases hp : Eval raw n s p <;> by_cases hq : Eval raw n s q <;> simp [hp,hq]
  | allLE t p ih =>
    intro n s
    simp only [compile]
    rw [tv_correct,tn_correct]
    simp only [holds,ih,Eval]
    constructor
    · intro h i hi; exact h ⟨i,Nat.lt_succ_of_le hi⟩
    · intro h i; exact h i.val (Nat.le_of_lt_succ i.isLt)
  | someLE t p ih =>
    intro n s
    simp only [compile]
    rw [tv_correct,tn_correct]
    simp only [holds,ih,Eval]
    constructor
    · rintro ⟨i,h⟩; exact ⟨i.val,Nat.le_of_lt_succ i.isLt,h⟩
    · rintro ⟨i,hi,h⟩; exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,h⟩


theorem both_depth {d : Nat} {a b : Gate} (ha : boundedDepth d a) (hb : boundedDepth d b) :
    boundedDepth (d+1) (both a b) := by
  intro i
  change boundedDepth d (if i.val = 0 then a else b)
  split
  · exact ha
  · exact hb

theorem either_depth {d : Nat} {a b : Gate} (ha : boundedDepth d a) (hb : boundedDepth d b) :
    boundedDepth (d+1) (either a b) := by
  intro i
  change boundedDepth d (if i.val = 0 then a else b)
  split
  · exact ha
  · exact hb

def formulaDepth : Formula → Nat
  | .strEq _ _ => 5
  | .not p => formulaDepth p+1
  | .and p q | .or p q => max (formulaDepth p) (formulaDepth q)+1
  | .implies p q => max (formulaDepth p) (formulaDepth q)+2
  | .allLE _ p | .someLE _ p => formulaDepth p+1
  | _ => 0

theorem compile_depth (p : Formula) : ∀ n len,
    boundedDepth (formulaDepth p) (compile n len p) := by
  induction p with
  | truth | falsum | eq | le | bit => intros; trivial
  | strEq i j =>
    intro n len
    apply both_depth
    · trivial
    · intro k
      apply both_depth <;> apply either_depth <;> trivial
  | not p ih =>
    intro n len
    exact ih n len
  | and p q ip iq | or p q ip iq =>
    intro n len
    first | apply both_depth | apply either_depth
    · exact depth_le (Nat.le_max_left ..) _ (ip n len)
    · exact depth_le (Nat.le_max_right ..) _ (iq n len)
  | implies p q ip iq =>
    intro n len
    apply either_depth
    · exact depth_le (Nat.le_max_left ..) _ (ip n len)
    · apply depth_mono
      exact depth_le (Nat.le_max_right ..) _ (iq n len)
  | allLE t p ih | someLE t p ih =>
    intro n len i
    exact ih (push i.val n) len


/-- `fanBound` charges every finite gate arity including a negation input. -/
def fanBound (B : Nat) : Gate → Prop
  | .const _ | .read _ _ => True
  | .neg g => 1 ≤ B ∧ fanBound B g
  | .all k f | .any k f => k ≤ B ∧ ∀ i, fanBound B (f i)

theorem fan_mono {A B : Nat} (h : A ≤ B) (g : Gate) :
    fanBound A g → fanBound B g := by
  induction g with
  | const | read => exact id
  | neg g ih => intro hg; exact ⟨Nat.le_trans hg.1 h,ih hg.2⟩
  | all k f ih | any k f ih =>
    intro hg
    exact ⟨Nat.le_trans hg.1 h,fun i => ih i (hg.2 i)⟩

theorem both_fan {B : Nat} {a b : Gate} (h : 2≤B)
    (ha : fanBound B a) (hb : fanBound B b) : fanBound B (both a b) := by
  refine ⟨h,?_⟩
  intro i
  change fanBound B (if i.val=0 then a else b)
  split
  · exact ha
  · exact hb

theorem either_fan {B : Nat} {a b : Gate} (h : 2≤B)
    (ha : fanBound B a) (hb : fanBound B b) : fanBound B (either a b) := by
  refine ⟨h,?_⟩
  intro i
  change fanBound B (if i.val=0 then a else b)
  split
  · exact ha
  · exact hb

def termBound (B : Nat) : NTerm → Nat
  | .var _ | .length _ => B
  | .zero => 0
  | .one => 1
  | .add a b => termBound B a + termBound B b
  | .mul a b => termBound B a * termBound B b

theorem tv_bound {B : Nat} {n len : Nat → Nat} (hn : ∀ j, n j≤B)
    (hl : ∀ j, len j≤B) (t : NTerm) : tv n len t ≤ termBound B t := by
  induction t with
  | var i => exact hn i
  | length i => exact hl i
  | zero | one => simp [tv,termBound]
  | add a b ia ib => exact Nat.add_le_add ia ib
  | mul a b ia ib => exact Nat.mul_le_mul ia ib

/-- Closed symbolic bound obtained only with addition/multiplication and
fixed formula recursion; the candidate range at each nesting is charged. -/
def widthBound (B : Nat) : Formula → Nat
  | .strEq _ _ => B+2
  | .not p => widthBound B p+2
  | .and p q | .or p q | .implies p q =>
    widthBound B p + widthBound B q + 2
  | .allLE t p | .someLE t p =>
    termBound B t + 1 + widthBound (B+termBound B t+1) p
  | _ => 2

theorem compile_fan (p : Formula) : ∀ {B} (n len : Nat → Nat),
    (∀ j, n j≤B) → (∀ j, len j≤B) →
    fanBound (widthBound B p) (compile n len p) := by
  induction p with
  | truth | falsum | eq | le | bit => intros; trivial
  | strEq i j =>
    intro B n len hn hl
    apply both_fan (by simp [widthBound] <;> omega)
    · trivial
    · refine ⟨Nat.le_trans (hl i) (by simp [widthBound]),?_⟩
      intro k
      apply both_fan (by simp [widthBound]) <;> apply either_fan (by simp [widthBound]) <;> simp [fanBound,widthBound]
  | not p ip =>
    intro B n len hn hl
    exact ⟨by simp [widthBound],fan_mono (by simp [widthBound]) _ (ip n len hn hl)⟩
  | and p q ip iq | or p q ip iq =>
    intro B n len hn hl
    first | apply both_fan | apply either_fan
    · simp [widthBound] <;> omega
    · exact fan_mono (by simp [widthBound] <;> omega) _ (ip n len hn hl)
    · exact fan_mono (by simp [widthBound] <;> omega) _ (iq n len hn hl)
  | implies p q ip iq =>
    intro B n len hn hl
    apply either_fan
    · simp [widthBound] <;> omega
    · refine ⟨by simp [widthBound] <;> omega,?_⟩
      exact fan_mono (by simp [widthBound] <;> omega) _ (ip n len hn hl)
    · exact fan_mono (by simp [widthBound] <;> omega) _ (iq n len hn hl)
  | allLE t p ip | someLE t p ip =>
    intro B n len hn hl
    have ht := tv_bound hn hl t
    change tv n len t+1 ≤ _ ∧ _
    refine ⟨by simp [widthBound] <;> omega,?_⟩
    intro i
    have hi : i.val ≤ termBound B t := by omega
    have hN : ∀ j, push i.val n j ≤ B+termBound B t+1 := by
      intro j
      cases j with
      | zero => exact Nat.le_trans hi (by omega)
      | succ j => exact Nat.le_trans (hn j) (by omega)
    have hL : ∀ j, len j ≤ B+termBound B t+1 := fun j => Nat.le_trans (hl j) (by omega)
    exact fan_mono (by simp [widthBound] <;> omega) _ (ip _ _ hN hL)


/-- The one-hot output bit for a positive candidate's being the first
bounded witness. The default-zero convention is handled separately. -/
def firstGate (t : NTerm) (p : Formula) (n len : Nat → Nat) (w : Nat) : Gate :=
  both (.const (decide (w ≤ tv n len t)))
    (both (compile (push w n) len p)
      (.all w (fun j => .neg (compile (push j.val n) len p))))

theorem firstGate_correct (t : NTerm) (p : Formula) (n : Nat → Nat)
    (s : Nat → List Bool) (w : Nat) :
    holds (bits s) (firstGate t p n (fun j => (s j).length) w) ↔
    w ≤ tn n s t ∧ Eval raw (push w n) s p ∧
      ∀ j < w, ¬ Eval raw (push j n) s p := by
  simp only [firstGate,both_holds,holds,decide_eq_true_eq,tv_correct,compile_correct]
  constructor
  · rintro ⟨h,hp,hn⟩
    exact ⟨h,hp,fun j hj => hn ⟨j,hj⟩⟩
  · rintro ⟨h,hp,hn⟩
    exact ⟨h,hp,fun j => hn j.val j.isLt⟩

theorem firstGate_depth (t : NTerm) (p : Formula) (n len : Nat → Nat) (w : Nat) :
    boundedDepth (formulaDepth p+4) (firstGate t p n len w) := by
  apply both_depth
  · trivial
  · apply both_depth
    · exact depth_mono _ _ (depth_mono _ _ (compile_depth p _ _))
    · intro j
      exact compile_depth p _ _

/-- Exact output-zero bit: a genuine minimum zero OR failure of every
bounded candidate. Nonzero output bits are just `firstGate`. -/
def selectGate (t : NTerm) (p : Formula) (n len : Nat → Nat) (w : Nat) : Gate :=
  if w=0 then either (firstGate t p n len 0) (.neg (compile n len (.someLE t p)))
  else firstGate t p n len w

theorem selectGate_zero (t : NTerm) (p : Formula) (n : Nat → Nat) (s : Nat → List Bool) :
    holds (bits s) (selectGate t p n (fun j => (s j).length) 0) ↔
      Eval raw (push (0 : Nat) n) s p ∨ ¬ Eval raw n s (.someLE t p) := by
  simp [selectGate,either_holds,firstGate_correct,holds,compile_correct]


theorem selectGate_correct (t : NTerm) (p : Formula) (n : Nat → Nat)
    (s : Nat → List Bool) (w : Nat) :
    holds (bits s) (selectGate t p n (fun j => (s j).length) w) ↔
      select t p n s = w := by
  rw [select_min_or_default]
  by_cases h : w=0
  · subst w
    simp [selectGate_zero]
  · simp [selectGate,h,firstGate_correct]

theorem selectGate_depth (t : NTerm) (p : Formula) (n len : Nat → Nat) (w : Nat) :
    boundedDepth (formulaDepth p+5) (selectGate t p n len w) := by
  by_cases hw : w=0
  · unfold selectGate
    rw [if_pos hw]
    apply either_depth
    · exact firstGate_depth t p n len 0
    · exact depth_mono _ _ (depth_mono _ _ (compile_depth (.someLE t p) _ _))
  · unfold selectGate
    rw [if_neg hw]
    exact depth_mono _ _ (firstGate_depth t p n len w)


/-- Multiplex a finite enumeration of numeric/environment cases using
checked one-hot tags. This does not insert free advice for variable
numeric parameters or variable string lengths. The caller must supply
their actual case indicators and bounds. -/
def mux (k : Nat) (tag payload : Fin k → Gate) : Gate :=
  .any k (fun i => both (tag i) (payload i))

theorem mux_correct {k : Nat} (X : Nat → Nat → Prop)
    (tag payload : Fin k → Gate) (j : Fin k)
    (h : ∀ i, holds X (tag i) ↔ i=j) :
    holds X (mux k tag payload) ↔ holds X (payload j) := by
  change (∃ i, holds X (both (tag i) (payload i))) ↔ _
  simp only [both_holds,h]
  exact ⟨fun ⟨i,hi,hp⟩ => hi ▸ hp,fun hp => ⟨j,rfl,hp⟩⟩

theorem mux_depth {k d : Nat} (tag payload : Fin k → Gate)
    (ht : ∀ i, boundedDepth d (tag i)) (hp : ∀ i, boundedDepth d (payload i)) :
    boundedDepth (d+2) (mux k tag payload) := by
  intro i
  exact both_depth (ht i) (hp i)

theorem mux_fan {k B : Nat} (tag payload : Fin k → Gate) (hk : k≤B) (hB : 2≤B)
    (ht : ∀ i, fanBound B (tag i)) (hp : ∀ i, fanBound B (payload i)) :
    fanBound B (mux k tag payload) :=
  ⟨hk,fun i => both_fan hB (ht i) (hp i)⟩

#print axioms depth_mono
#print axioms depth_le
#print axioms both_holds
#print axioms either_holds
#print axioms iff_holds
#print axioms tv_correct
#print axioms bits_ext
#print axioms compile_correct
#print axioms both_depth
#print axioms either_depth
#print axioms compile_depth
#print axioms fan_mono
#print axioms both_fan
#print axioms either_fan
#print axioms tv_bound
#print axioms compile_fan
#print axioms firstGate_correct
#print axioms firstGate_depth
#print axioms selectGate_zero
#print axioms selectGate_correct
#print axioms selectGate_depth
#print axioms mux_correct
#print axioms mux_depth
#print axioms mux_fan
end ATG.BoundedFormulaCircuit
