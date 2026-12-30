import Std
namespace D2874

/-- One local truth-table implication for output coordinate j. -/
def Clause {A I : Type} (f : A→I→Bool) (p : A) (j : I)
    (x : A) (y : I→Bool) : Prop := x≠p ∨ y j=f p j

def flipAt {I : Type} [DecidableEq I] (v : I→Bool) (j : I) : I→Bool :=
  fun i => if i=j then !(v i) else v i

theorem local_single_deletion {A I : Type} [DecidableEq I]
    (f : A→I→Bool) (p : A) (j : I) :
    ¬Clause f p j p (flipAt (f p) j) ∧
    ∀ q k, (q≠p ∨ k≠j) → Clause f q k p (flipAt (f p) j) := by
  constructor
  · simp [Clause,flipAt]
  · intro q k h
    rcases h with hq|hk
    · exact Or.inl (Ne.symm hq)
    · by_cases hq : q=p
      · subst q
        exact Or.inr (by simp [flipAt,hk])
      · exact Or.inl (Ne.symm hq)

/-- Reversible suffix cannot erase a deliberate local error. -/
theorem suffix_keeps_difference {A I : Type} [DecidableEq I]
    (f : A→I→Bool) (p : A) (j : I)
    (suffix : (I→Bool)→(I→Bool)) (hinj : Function.Injective suffix) :
    suffix (flipAt (f p) j) ≠ suffix (f p) := by
  intro h
  have he := congrFun (hinj h) j
  simp [flipAt] at he

theorem prefix_reachable {A : Type} (pre : A→A) (h : Function.Surjective pre)
    (p : A) : ∃ source, pre source=p := h p

def cmp0 (d x y : Bool) : Bool := !d || x || y
def cmp1 (d x y : Bool) : Bool := !d || !x || !y

theorem cmp_equal_forces_false (d x : Bool)
    (h0 : cmp0 d x x=true) (h1 : cmp1 d x x=true) : d=false := by
  cases d <;> cases x <;> simp_all [cmp0,cmp1]

theorem cmp_const0_deletion :
    cmp0 true false false=false ∧ cmp1 true false false=true := by decide

theorem cmp_const1_deletion :
    cmp1 true true true=false ∧ cmp0 true true true=true := by decide

#print axioms local_single_deletion
#print axioms suffix_keeps_difference
#print axioms prefix_reachable
#print axioms cmp_equal_forces_false
#print axioms cmp_const0_deletion
#print axioms cmp_const1_deletion
end D2874
