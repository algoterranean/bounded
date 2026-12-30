import Std
namespace R2985
variable {W T : Type}
variable (Val : W→Prop)
variable (menu : List T) (lift : T→W) (proj : W→T)

def covered (Val : W→Prop) (menu : List T) (lift : T→W) : Prop :=
    ∃ t ∈ menu, Val (lift t)

-- We need only the compensation direction on visible projected tuples,
-- not a global reduction or syntactically equivalent raw formula.
theorem failed_candidate_missing
    (comp : ∀ w,Val w→proj w∈menu→Val (lift (proj w)))
    (no : ¬covered Val menu lift) {w : W} (hw : Val w) :
    proj w ∉ menu := by
  intro hm
  exact no ⟨proj w,hm,comp w hw hm⟩

theorem hidden_extract {P : T→Prop}
    (projOK : ∀ w,Val w→P (proj w))
    (comp : ∀ w,Val w→proj w∈menu→Val (lift (proj w)))
    (no : ¬covered Val menu lift) {w : W} (hw : Val w) :
    P (proj w) ∧ proj w ∉ menu :=
  ⟨projOK w hw,failed_candidate_missing Val menu lift proj comp no hw⟩

-- Correct transcript first-appearance provenance: later proof
-- metadata cannot change the sign chosen at the first literal key.
variable {K : Type} [DecidableEq K]

def firstMeta (k : K) : List (K×Nat)→Option Nat
    | [] => none
    | (x,m)::rows => if x=k then some m else firstMeta k rows

theorem firstMeta_append {k : K} {rows tail : List (K×Nat)} {m : Nat}
    (h : firstMeta k rows=some m) :
    firstMeta k (rows++tail)=some m := by
  induction rows with
  | nil => simp [firstMeta] at h
  | cons x xs ih =>
    simp only [List.cons_append,firstMeta] at h ⊢
    split at h <;> rename_i he
    · simp [he,h]
    · simp [he,ih h]

-- For a repeated raw key the old witness lift/projection is valid on
-- ANY actual submitted Val witness, not merely first-context witness.
theorem later_witness_escape {k : K} {rows tail : List (K×Nat)} {m : Nat}
    {menus : Nat→List T} {lifts : Nat→T→W} {projs : Nat→W→T}
    (h : firstMeta k rows=some m)
    (comp : ∀ w,Val w→projs m w∈menus m→Val (lifts m (projs m w)))
    (no : ¬covered Val (menus m) (lifts m)) {w : W} (hw : Val w) :
    firstMeta k (rows++tail)=some m ∧ projs m w ∉ menus m :=
  ⟨firstMeta_append h,failed_candidate_missing Val (menus m) (lifts m) (projs m) comp no hw⟩

#print axioms failed_candidate_missing
#print axioms hidden_extract
#print axioms firstMeta_append
#print axioms later_witness_escape
end R2985
