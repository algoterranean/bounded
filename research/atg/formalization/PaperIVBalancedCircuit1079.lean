import PaperIVBalancedGate1078
import PaperIVBalancedCompareRows1078

/-! Typed globally allocated acyclic Boolean circuits. Each gate can
name inputs or strictly earlier outputs only. No free auxiliary wire
is hidden. All equations share one homogeneous chart. -/
namespace ATG.PaperIVBalanced1079
open PaperIVBalanced1078 SparsePLSPoint

inductive Op (α : Type*)
  | zero | one | copy (a : α) | neg (a : α) | xor (a b : α) | and (a b : α)
  deriving Repr

def Op.eval {α : Type*} (t : Bool) (x : α→Bool) : Op α→Bool
  | .zero=>false
  | .one=>t
  | .copy a=>x a
  | .neg a=>addF (x a) t
  | .xor a b=>addF (x a) (x b)
  | .and a b=>mulF (x a) (x b)

def Op.compile {α β : Type*} (t z : β) (f : α→β) : Op α→GateEquation β
  | .zero=>.zero z
  | .one=>.one z t
  | .copy a=>.copy z (f a)
  | .neg a=>.neg z (f a) t
  | .xor a b=>.xor z (f a) (f b)
  | .and a b=>.and z (f a) (f b)

theorem op_compile_exact {α β : Type*} (t z : β) (f : α→β)
    (x : β→Bool) (op : Op α) :
    gateCondition x (op.compile t z f) ↔ x z=op.eval (x t) (x∘f) := by
  cases op <;> rfl

theorem op_zero {α : Type*} (x : α→Bool) (h : ∀ a,x a=false) (op : Op α) :
    op.eval false x=false := by
  cases op <;> simp [Op.eval,h,addF,mulF]

abbrev Wire (n k : Nat) := Sum (Option (Fin n)) (Fin k)
abbrev Program (n k : Nat) := (i : Fin k)→Op (Fin n ⊕ Fin i.val)

def chart {n k : Nat} : Wire n k := .inl none
def input {n k : Nat} (j : Fin n) : Wire n k := .inl (some j)
def wire {n k : Nat} (i : Fin k) : Wire n k := .inr i

def operand {n k : Nat} (i : Fin k) : Fin n ⊕ Fin i.val→Wire n k
  | .inl j=>input j
  | .inr j=>wire ⟨j.val,j.isLt.trans i.isLt⟩

def evalGate {n k : Nat} (G : Program n k) (t : Bool) (a : Fin n→Bool) (i : Fin k) :
    Bool := (G i).eval t (fun r=>match r with
      | .inl j=>a j
      | .inr j=>evalGate G t a ⟨j.val,j.isLt.trans i.isLt⟩)
termination_by i.val
decreasing_by exact j.isLt

def valuation {n k : Nat} (G : Program n k) (t : Bool) (a : Fin n→Bool) : Wire n k→Bool
  | .inl none=>t
  | .inl (some j)=>a j
  | .inr i=>evalGate G t a i

def guards (n k : Nat) : List (GateEquation (Wire n k)) :=
  (List.finRange n).map (fun j=>.inputGuard (input j) chart)

def gateRows {n k : Nat} (G : Program n k) : List (GateEquation (Wire n k)) :=
  (List.finRange k).map (fun i=>(G i).compile chart (wire i) (operand i))

def sourceRows {n k : Nat} (G : Program n k) := guards n k ++ gateRows G

theorem sourceRows_length {n k : Nat} (G : Program n k) : (sourceRows G).length=n+k := by
  simp [sourceRows,guards,gateRows]

theorem evalGate_exact {n k : Nat} (G : Program n k) (t : Bool) (a : Fin n→Bool) (i : Fin k) :
    evalGate G t a i=(G i).eval t (valuation G t a ∘ operand i) := by
  rw [evalGate]
  congr 1
  funext j
  cases j <;> rfl

theorem valuation_satisfies {n k : Nat} (G : Program n k) (t : Bool) (a : Fin n→Bool)
    (h : ∀ j,t=true ∨ a j=false) : satisfiesRows (valuation G t a) (sourceRows G) := by
  intro r hr
  rcases List.mem_append.mp hr with hr|hr
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
    exact h j
  · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hr
    exact (op_compile_exact _ _ _ _ _).mpr (evalGate_exact G t a i)

theorem valuation_unique {n k : Nat} (G : Program n k) (x : Wire n k→Bool)
    (h : satisfiesRows x (sourceRows G)) :
    x=valuation G (x chart) (fun j=>x (input j)) := by
  let y:=valuation G (x chart) (fun j=>x (input j))
  have he (i : Fin k) : x (wire i)=y (wire i) := by
    apply (Nat.strongRecOn (motive:=fun a : Nat=>∀ i : Fin k,i.val=a→x (wire i)=y (wire i)) i.val) _ i rfl
    intro l ih i hi
    have hr:=h ((G i).compile chart (wire i) (operand i))
      (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    rw [op_compile_exact] at hr
    have hy : y (wire i)=(G i).eval (x chart) (y∘operand i) := evalGate_exact G _ _ i
    rw [hr,hy]
    congr 1
    funext j
    cases j with
    | inl j=>rfl
    | inr j=>exact ih j.val (hi ▸ j.isLt) ⟨j.val,j.isLt.trans i.isLt⟩ rfl
  funext v
  cases v with
  | inl a=>cases a <;> rfl
  | inr i=>exact he i

theorem chart_false_zero {n k : Nat} (G : Program n k) (x : Wire n k→Bool)
    (h : satisfiesRows x (sourceRows G)) (ht : x chart=false) :
    ∀ v,x v=false := by
  have hin (j : Fin n) : x (input j)=false := by
    have hr:=h (.inputGuard (input j) chart) (List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))
    change x chart=true ∨ x (input j)=false at hr
    exact hr.resolve_left (by simp [ht])
  have he (i : Fin k) : x (wire i)=false := by
    apply (Nat.strongRecOn (motive:=fun a : Nat=>∀ i : Fin k,i.val=a→x (wire i)=false) i.val) _ i rfl
    intro l ih i hi
    have hr:=h ((G i).compile chart (wire i) (operand i))
      (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    rw [op_compile_exact,ht] at hr
    rw [hr]
    apply op_zero
    intro j
    cases j with
    | inl j=>exact hin j
    | inr j=>exact ih j.val (hi ▸ j.isLt) ⟨j.val,j.isLt.trans i.isLt⟩ rfl
  intro v
  cases v with
  | inl a=>cases a with | none=>exact ht | some j=>exact hin j
  | inr i=>exact he i

theorem nonzero_chart {n k : Nat} (G : Program n k) (x : Wire n k→Bool)
    (h : satisfiesRows x (sourceRows G)) (hn : ∃ v,x v=true) : x chart=true := by
  cases ht : x chart with
  | true=>rfl
  | false=>obtain ⟨v,hv⟩:=hn; rw [chart_false_zero G x h ht v] at hv; contradiction

theorem nonzero_unique_valuation {n k : Nat} (G : Program n k) (a : Fin n→Bool) :
    ∃! x : Wire n k→Bool,
      satisfiesRows x (sourceRows G) ∧ (∃ v,x v=true) ∧ ∀ j,x (input j)=a j := by
  refine ⟨valuation G true a,⟨valuation_satisfies G true a (fun _=>Or.inl rfl),⟨chart,rfl⟩,fun _=>rfl⟩,?_⟩
  intro x hx
  have ht:=nonzero_chart G x hx.1 hx.2.1
  have he:=valuation_unique G x hx.1
  rw [ht,show (fun j=>x (input j))=a from funext hx.2.2] at he
  exact he

end ATG.PaperIVBalanced1079
