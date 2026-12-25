import PaperIVBalancedOccurrence1077
import Mathlib.Data.Fintype.Card

/-! Actual printed row semantics and general factor-free second Veronese
coordinates for the sparse compiler. Over F₂ every symmetric nonzero
matrix with all minors zero has the unique normalized outer factor
obtained from its diagonal, with no pivot search or square roots. -/
namespace ATG.PaperIVBalanced1077
open SparsePLSPoint

theorem addF_false (a : Bool) : addF a false=a := by cases a <;> rfl
theorem addF_false_left (a : Bool) : addF false a=a := by cases a <;> rfl
theorem addF_assoc (a b c : Bool) : addF (addF a b) c=addF a (addF b c) := by
  cases a <;> cases b <;> cases c <;> rfl

def rowEval {β : Type*} (z : β→Bool) : Polynomial β → Bool
  | [] => false
  | (a,b)::l => addF (mulF (z a) (z b)) (rowEval z l)

theorem eval_append {β : Type*} (z : β→Bool) (p q : Polynomial β) :
    rowEval z (p++q)=addF (rowEval z p) (rowEval z q) := by
  induction p with
  | nil => simp [rowEval,addF_false_left]
  | cons e l ih =>
    rcases e with ⟨a,b⟩
    simp only [List.cons_append,rowEval,ih,addF_assoc]

theorem eval_option {β : Type*} (z : β→Bool) (p : Option (β×β)) :
    rowEval z p.toList=qvalue z p := by
  cases p with
  | none => rfl
  | some p => rcases p with ⟨a,b⟩; simp [rowEval,qvalue,addF_false]

def LiteralPoint {β : Type*} (ps : List (Polynomial β)) (z : β→Bool) : Prop :=
  (∀ p∈ps,rowEval z p=false) ∧ ∃ v,z v=true

variable {α : Type*} [DecidableEq α] {m : Nat}

theorem eval_lifted_row (R : System α m) (z : Variable α m→Bool) (r : Fin m) :
    rowEval z (sourceRow R r)=liftValue R z r := by
  have hl : List.finRange 3=[0,1,2] := by decide
  rw [sourceRow,hl]
  have ht : ([0,1,2] : List (Fin 3)).filterMap (liftedTerm R r)=
      (liftedTerm R r 0).toList++(liftedTerm R r 1).toList++(liftedTerm R r 2).toList := by
    cases h0 : liftedTerm R r 0 <;> cases h1 : liftedTerm R r 1 <;>
      cases h2 : liftedTerm R r 2 <;> simp [h0,h1,h2]
  rw [ht,eval_append,eval_append,eval_option,eval_option,eval_option]
  rfl

theorem eval_equality_row {β : Type*} (z : β→Bool) (e : β×β) :
    rowEval z (equalityRow e)=addF (sq (z e.1)) (sq (z e.2)) := by
  rcases e with ⟨a,b⟩
  simp [equalityRow,rowEval,SparsePLSPoint.sq,addF_false]

theorem literal_split_iff (zero : α) (R : System α m) (rs : List (Fin m))
    (roots : List α) (os : List (Occ m)) (hr : ∀ r,r∈rs) (z : Variable α m→Bool) :
    LiteralPoint (allRows zero R rs roots os) z ↔ SplitPoint zero R roots os z := by
  constructor
  · intro h
    refine ⟨?_,?_,h.2⟩
    · intro r
      have h' := h.1 (sourceRow R r) (List.mem_append_left _ (List.mem_map.mpr ⟨r,hr r,rfl⟩))
      exact (eval_lifted_row R z r).symm.trans h'
    · intro e he
      have h' := h.1 (equalityRow e) (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩))
      exact (eval_equality_row z e).symm.trans h'
  · intro h
    refine ⟨?_,h.2.2⟩
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hp
      exact (eval_lifted_row R z r).trans (h.1 r)
    · obtain ⟨e,he,rfl⟩:=List.mem_map.mp hp
      exact (eval_equality_row z e).trans (h.2.1 e he)

/-- Matrix witnesses are genuine all-minor symmetric nonzero second
Veronese points, with rows of linear constraints on their entries. -/
def linearEval {β : Type*} (W : β→β→Bool) : Polynomial β → Bool
  | [] => false
  | (a,b)::l => addF (W a b) (linearEval W l)

def outer {β : Type*} (z : β→Bool) (a b : β) : Bool := mulF (z a) (z b)

theorem outer_linear_eval {β : Type*} (z : β→Bool) (p : Polynomial β) :
    linearEval (outer z) p=rowEval z p := by
  induction p with
  | nil => rfl
  | cons e l ih => rcases e with ⟨a,b⟩; simp [linearEval,rowEval,outer,ih]

def Symmetric {β : Type*} (W : β→β→Bool) : Prop := ∀ i j,W i j=W j i

def MinorsZero {β : Type*} (W : β→β→Bool) : Prop :=
  ∀ i j a b,mulF (W i a) (W j b)=mulF (W i b) (W j a)

def diagonal {β : Type*} (W : β→β→Bool) : β→Bool := fun i=>W i i

theorem nonzero_diagonal {β : Type*} (W : β→β→Bool) (hs : Symmetric W)
    (hm : MinorsZero W) (hn : ∃ i j,W i j=true) : ∃ t,W t t=true := by
  obtain ⟨i,j,h⟩ := hn
  have hd:=hm i j i j
  rw [h,←hs i j,h] at hd
  have hi : W i i=true := by
    cases hi : W i i <;> simp_all [mulF]
  exact ⟨i,hi⟩

theorem factor_diagonal {β : Type*} (W : β→β→Bool) (hs : Symmetric W)
    (hm : MinorsZero W) (hn : ∃ i j,W i j=true) :
    W=outer (diagonal W) := by
  obtain ⟨t,ht⟩:=nonzero_diagonal W hs hm hn
  have hfactor (i j : β) : W i j=mulF (W i t) (W j t) := by
    have h:=hm i t j t
    rw [ht,hs t j] at h
    simpa [mulF] using h
  have hdiag (i : β) : diagonal W i=W i t := by
    change W i i=W i t
    rw [hfactor i i,show mulF (W i t) (W i t)=W i t from sq_eq _]
  funext i j
  rw [outer,hdiag,hdiag]
  exact hfactor i j

theorem diagonal_outer {β : Type*} (z : β→Bool) : diagonal (outer z)=z := by
  funext i
  exact sq_eq (z i)

def CoordinatePoint {β : Type*} (ps : List (Polynomial β)) (W : β→β→Bool) : Prop :=
  Symmetric W ∧ MinorsZero W ∧ (∃ i j,W i j=true) ∧ ∀ p∈ps,linearEval W p=false

theorem outer_coordinate {β : Type*} (ps : List (Polynomial β)) (z : β→Bool)
    (h : LiteralPoint ps z) : CoordinatePoint ps (outer z) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    unfold outer mulF
    exact Bool.and_comm _ _
  · intro i j a b
    unfold outer mulF
    cases hi : z i <;> cases hj : z j <;> cases ha : z a <;> cases hb : z b <;> rfl
  · obtain ⟨a,ha⟩:=h.2
    exact ⟨a,a,by change mulF (z a) (z a)=true; rw [show mulF (z a) (z a)=z a from sq_eq _,ha]⟩
  · intro p hp
    rw [outer_linear_eval]
    exact h.1 p hp

theorem coordinate_factor {β : Type*} (ps : List (Polynomial β)) (W : β→β→Bool)
    (h : CoordinatePoint ps W) : W=outer (diagonal W) ∧ LiteralPoint ps (diagonal W) := by
  have he:=factor_diagonal W h.1 h.2.1 h.2.2.1
  refine ⟨he,?_⟩
  constructor
  · intro p hp
    rw [←outer_linear_eval,←he]
    exact h.2.2.2 p hp
  · exact nonzero_diagonal W h.1 h.2.1 h.2.2.1

theorem coordinate_iff_unique_factor {β : Type*} (ps : List (Polynomial β))
    (W : β→β→Bool) :
    CoordinatePoint ps W ↔ ∃! z : β→Bool,LiteralPoint ps z ∧ W=outer z := by
  constructor
  · intro h
    have he:=coordinate_factor ps W h
    refine ⟨diagonal W,⟨he.2,he.1⟩,?_⟩
    intro z hz
    rw [hz.2,diagonal_outer]
  · rintro ⟨z,⟨hz,he⟩,_⟩
    rw [he]
    exact outer_coordinate ps z hz

theorem sparse_coordinate_totality_iff (zero : α) (R : System α m)
    (rs : List (Fin m)) (roots : List α) (os : List (Occ m))
    (hr : ∀ r,r∈rs) (ha : ∀ a,a∈roots) (ho : ∀ o,o∈os) :
    (∃ x,SourcePoint R x) ↔
      ∃ W,CoordinatePoint (allRows zero R rs roots os) W := by
  constructor
  · rintro ⟨x,hx⟩
    have hz := pull_point zero R roots os x hx
    exact ⟨outer (pull zero R x),outer_coordinate _ _
      ((literal_split_iff zero R rs roots os hr _).mpr hz)⟩
  · rintro ⟨W,hW⟩
    have hz := (coordinate_factor _ W hW).2
    exact ⟨project (diagonal W),project_point zero R roots os ha ho _
      ((literal_split_iff zero R rs roots os hr _).mp hz)⟩

#print axioms addF_false
#print axioms addF_false_left
#print axioms addF_assoc
#print axioms eval_append
#print axioms eval_option
#print axioms eval_lifted_row
#print axioms eval_equality_row
#print axioms literal_split_iff
#print axioms outer_linear_eval
#print axioms nonzero_diagonal
#print axioms factor_diagonal
#print axioms diagonal_outer
#print axioms outer_coordinate
#print axioms coordinate_factor
#print axioms coordinate_iff_unique_factor
#print axioms sparse_coordinate_totality_iff
end ATG.PaperIVBalanced1077
