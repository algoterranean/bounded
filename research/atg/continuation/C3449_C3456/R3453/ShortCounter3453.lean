import Std
namespace ShortCounter3453

variable {E D F : Type}
variable (legal : E → D → Prop) (marked sat : F → Prop)
variable (clock : E → D → F → Bool → Prop)
def good (e : E) (d : D) (f : F) : Prop :=
  (clock e d f true ∧ sat f) ∨ (clock e d f false ∧ ¬sat f)
def Positive : Prop := ∃ e d, legal e d ∧ ∀ f, marked f → good sat clock e d f
def PlainNegative : Prop :=
  ∀ e d, ∃ f, legal e d → marked f ∧ ¬good sat clock e d f

theorem plain_not (h : PlainNegative legal marked sat clock) :
    ¬Positive legal marked sat clock := by
  intro hp
  obtain ⟨e,d,hl,hgood⟩ := hp
  obtain ⟨f,h⟩ := h e d
  exact (h hl).2 (hgood f (h hl).1)

theorem classical_plain [Nonempty F] (h : ¬Positive legal marked sat clock) :
    PlainNegative legal marked sat clock := by
  classical
  intro e d
  by_cases hl : legal e d
  · have hn : ¬∀ f, marked f → good sat clock e d f :=
      fun hg => h ⟨e,d,hl,hg⟩
    apply Classical.byContradiction
    intro hh
    apply hn
    intro f hm
    apply Classical.byContradiction
    intro hbad
    exact hh ⟨f,fun _ => ⟨hm,hbad⟩⟩
  · exact ⟨Classical.choice inferInstance,fun hleg => False.elim (hl hleg)⟩

-- No effective witness, sign, or decidability of the legal guard is needed.
theorem short_menu_impossible (size : F → Nat) (B : Nat)
    (e : E) (d : D) (hl : legal e d)
    (hs : ∀ f, size f ≤ B → marked f → good sat clock e d f)
    (bad : ∃ f, size f ≤ B ∧ (legal e d →
      marked f ∧ ¬good sat clock e d f)) : False := by
  obtain ⟨f,hsize,h⟩ := bad
  exact (h hl).2 (hs f hsize (h hl).1)

theorem all_counterexamples_long (size : F → Nat) (B : Nat)
    (e : E) (d : D) (hl : legal e d)
    (hs : ∀ f, size f ≤ B → marked f → good sat clock e d f)
    (f : F) (hf : legal e d → marked f ∧ ¬good sat clock e d f) :
    B < size f := by
  have hn : ¬ size f ≤ B := fun hle => (hf hl).2 (hs f hle (hf hl).1)
  omega

-- If the least admissible positive unary name is a, the sorted distinct
-- remaining names cost at least a+(a+1)+... .
def orderedFrom : Nat → List Nat → Prop
  | _, [] => True
  | a, b::bs => a ≤ b ∧ orderedFrom (b+1) bs

theorem orderedCost (a : Nat) (xs : List Nat) (h : orderedFrom a xs) :
    2*a*xs.length + xs.length*(xs.length-1) ≤ 2*xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    simp only [orderedFrom] at h
    have hi := ih (b+1) h.2
    have ha : 2*a*bs.length ≤ 2*b*bs.length :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h.1)
    have hb : 2*a ≤ 2*b := Nat.mul_le_mul_left 2 h.1
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.mul_add,
      Nat.add_sub_cancel] at *
    cases hs : bs.length with
    | zero => simp at *; omega
    | succ n =>
      simp only [hs, Nat.add_sub_cancel] at *
      simp only [Nat.mul_add, Nat.add_mul] at *
      omega

theorem unaryNameBound (xs : List Nat) (h : orderedFrom 1 xs)
    (n : Nat) (paid : 3*xs.sum ≤ n) :
    xs.length * xs.length ≤ 2*n := by
  have hh := orderedCost 1 xs h
  cases hk : xs.length with
  | zero => simp
  | succ k =>
    simp only [hk, Nat.add_sub_cancel,
      Nat.mul_add, Nat.add_mul] at *
    omega

theorem unaryNameExact (xs : List Nat) (h : orderedFrom 1 xs)
    (n : Nat) (paid : 3*xs.sum ≤ n) :
    3*xs.length*(xs.length+1) ≤ 2*n := by
  rw [Nat.mul_assoc]
  have hh := orderedCost 1 xs h
  cases hk : xs.length with
  | zero => simp
  | succ k =>
    simp only [hk, Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul] at *
    omega

#print axioms plain_not
#print axioms classical_plain
#print axioms short_menu_impossible
#print axioms all_counterexamples_long
#print axioms orderedCost
#print axioms unaryNameBound
#print axioms unaryNameExact
end ShortCounter3453
