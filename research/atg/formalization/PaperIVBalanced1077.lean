import SparsePLSPoint
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Basic

/-! Exact bounded-occurrence homogeneous quadratic compilation.
Each source polynomial has three available monomial slots, with None
for an empty slot. Each occurrence (including padded slots) of a variable
gets a fresh coordinate, connected along a path to its original root
coordinate by homogeneous equality quadrics. Padded slots are assigned
to a designated root and never appear in a rewritten source equation.
This module proves the ordinary finite algebraic construction, not an
internal bounded-arithmetic proof of its complexity-theoretic upper bound. -/
namespace ATG.PaperIVBalanced1077
open SparsePLSPoint

abbrev Occ (m : Nat) := Fin m × Fin 3 × Bool
abbrev Variable (α : Type*) (m : Nat) := α ⊕ Occ m
abbrev System (α : Type*) (m : Nat) := Fin m → Fin 3 → Option (α × α)

def originOf {α : Type*} {m : Nat} (zero : α) (R : System α m) (o : Occ m) : α :=
  match R o.1 o.2.1 with
  | none => zero
  | some (a,b) => if o.2.2 then b else a

def origin {α : Type*} {m : Nat} (zero : α) (R : System α m) : Variable α m → α
  | .inl a => a
  | .inr o => originOf zero R o

def qvalue {α : Type*} (x : α → Bool) : Option (α × α) → Bool
  | none => false
  | some (a,b) => mulF (x a) (x b)

def eval3 (f : Fin 3 → Bool) : Bool := addF (addF (f 0) (f 1)) (f 2)

def srcValue {α : Type*} {m : Nat} (R : System α m) (x : α→Bool) (r : Fin m) : Bool :=
  eval3 (fun j=>qvalue x (R r j))

def liftedTerm {α : Type*} {m : Nat} (R : System α m) (r : Fin m) (j : Fin 3) :
    Option (Variable α m × Variable α m) :=
  match R r j with
  | none => none
  | some _ => some (.inr (r,j,false),.inr (r,j,true))

def liftValue {α : Type*} {m : Nat} (R : System α m) (z : Variable α m→Bool)
    (r : Fin m) : Bool :=
  eval3 (fun j=>qvalue z (liftedTerm R r j))

def pull {α : Type*} {m : Nat} (zero : α) (R : System α m) (x : α→Bool) :
    Variable α m→Bool := x ∘ origin zero R

def project {α : Type*} {m : Nat} (z : Variable α m→Bool) : α→Bool :=
  fun a=>z (.inl a)

theorem pull_term {α : Type*} {m : Nat} (zero : α) (R : System α m)
    (x : α→Bool) (r : Fin m) (j : Fin 3) :
    qvalue (pull zero R x) (liftedTerm R r j)=qvalue x (R r j) := by
  cases h : R r j with
  | none => simp [h,liftedTerm,qvalue]
  | some p => rcases p with ⟨a,b⟩; simp [h,liftedTerm,qvalue,pull,origin,originOf]

theorem pull_row {α : Type*} {m : Nat} (zero : α) (R : System α m)
    (x : α→Bool) (r : Fin m) :
    liftValue R (pull zero R x) r=srcValue R x r := by
  simp only [liftValue,srcValue,eval3,pull_term]

theorem project_pull {α : Type*} {m : Nat} (zero : α) (R : System α m) (x : α→Bool) :
    project (pull zero R x)=x := rfl

def links {β : Type*} (root : β) : List β → List (β×β)
  | [] => []
  | a::l => (root,a)::links a l

theorem links_length {β : Type*} (root : β) (l : List β) :
    (links root l).length=l.length := by
  induction l generalizing root with
  | nil => rfl
  | cons a l ih => simp [links,ih]

theorem links_vertices {β : Type*} (root : β) (l : List β) (e : β×β)
    (h : e∈links root l) : e.1∈root::l ∧ e.2∈root::l := by
  induction l generalizing root with
  | nil => simp [links] at h
  | cons a l ih =>
    simp only [links,List.mem_cons] at h
    rcases h with rfl|h
    · simp
    · obtain ⟨h1,h2⟩:=ih a h
      exact ⟨List.mem_cons_of_mem _ h1,List.mem_cons_of_mem _ h2⟩

theorem links_coherent {β : Type*} (z : β→Bool) (root : β) (l : List β)
    (h : ∀ e∈links root l,z e.1=z e.2) : ∀ v∈l,z v=z root := by
  induction l generalizing root with
  | nil => simp
  | cons a l ih =>
    have ha : z root=z a:=h (root,a) (by simp [links])
    have htail : ∀ e∈links a l,z e.1=z e.2:=fun e he=>h e (by simp [links,he])
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ha.symm
    · exact (ih a htail v hv).trans ha.symm

variable {α : Type*} [DecidableEq α] {m : Nat}

def fiber (zero : α) (R : System α m) (os : List (Occ m)) (a : α) :
    List (Variable α m) :=
  (os.filter (fun o=>decide (originOf zero R o=a))).map Sum.inr

def eqEdges (zero : α) (R : System α m) (roots : List α) (os : List (Occ m)) :
    List (Variable α m × Variable α m) :=
  roots.flatMap (fun a=>links (.inl a) (fiber zero R os a))

theorem mem_fiber_iff (zero : α) (R : System α m) (os : List (Occ m)) (a : α)
    (o : Occ m) : Sum.inr o∈fiber zero R os a ↔ o∈os ∧ originOf zero R o=a := by
  simp [fiber]

theorem fiber_origin (zero : α) (R : System α m) (os : List (Occ m)) (a : α)
    (v : Variable α m) (h : v∈fiber zero R os a) : origin zero R v=a := by
  cases v with
  | inl v => simp [fiber] at h
  | inr o => exact ((mem_fiber_iff zero R os a o).mp h).2

theorem eq_edge_origin (zero : α) (R : System α m) (roots : List α) (os : List (Occ m))
    (e : Variable α m×Variable α m) (h : e∈eqEdges zero R roots os) :
    origin zero R e.1=origin zero R e.2 := by
  obtain ⟨a,ha,he⟩:=List.mem_flatMap.mp h
  obtain ⟨h1,h2⟩:=links_vertices (.inl a) (fiber zero R os a) e he
  have hh (v : Variable α m) (hv : v∈Sum.inl a::fiber zero R os a) :
      origin zero R v=a := by
    rcases List.mem_cons.mp hv with rfl|hv
    · rfl
    · exact fiber_origin zero R os a v hv
  exact (hh _ h1).trans (hh _ h2).symm

def SourcePoint (R : System α m) (x : α→Bool) : Prop :=
  (∀ r,srcValue R x r=false) ∧ ∃ a,x a=true

def SplitPoint (zero : α) (R : System α m) (roots : List α) (os : List (Occ m))
    (z : Variable α m→Bool) : Prop :=
  (∀ r,liftValue R z r=false) ∧
  (∀ e∈eqEdges zero R roots os,addF (sq (z e.1)) (sq (z e.2))=false) ∧
  ∃ v,z v=true

theorem pull_point (zero : α) (R : System α m) (roots : List α) (os : List (Occ m))
    (x : α→Bool) (h : SourcePoint R x) : SplitPoint zero R roots os (pull zero R x) := by
  refine ⟨fun r=> (pull_row zero R x r).trans (h.1 r),?_,?_⟩
  · intro e he
    apply (same_anchor _ _).mpr
    exact congrArg x (eq_edge_origin zero R roots os e he)
  · obtain ⟨a,ha⟩:=h.2
    exact ⟨.inl a,ha⟩

theorem coherence (zero : α) (R : System α m) (roots : List α) (os : List (Occ m))
    (hr : ∀ a,a∈roots) (ho : ∀ o,o∈os) (z : Variable α m→Bool)
    (h : ∀ e∈eqEdges zero R roots os,addF (sq (z e.1)) (sq (z e.2))=false) :
    z=pull zero R (project z) := by
  funext v
  cases v with
  | inl a => rfl
  | inr o =>
    let a:=originOf zero R o
    have hlocal : ∀ e∈links (Sum.inl a) (fiber zero R os a),z e.1=z e.2 := by
      intro e he
      apply (same_anchor _ _).mp
      exact h e (List.mem_flatMap.mpr ⟨a,hr a,he⟩)
    exact links_coherent z (.inl a) (fiber zero R os a) hlocal (.inr o)
      ((mem_fiber_iff zero R os a o).mpr ⟨ho o,rfl⟩)

theorem project_point (zero : α) (R : System α m) (roots : List α) (os : List (Occ m))
    (hr : ∀ a,a∈roots) (ho : ∀ o,o∈os) (z : Variable α m→Bool)
    (h : SplitPoint zero R roots os z) : SourcePoint R (project z) := by
  have hc:=coherence zero R roots os hr ho z h.2.1
  constructor
  · intro r
    rw [←pull_row zero R (project z) r,←hc]
    exact h.1 r
  · obtain ⟨v,hv⟩:=h.2.2
    exact ⟨origin zero R v, by rw [hc] at hv; exact hv⟩

/-- Exact unique extension along the actual equality edges: no extra
projective point at infinity is introduced, including padding coordinates. -/
theorem point_iff_unique_extension (zero : α) (R : System α m) (roots : List α)
    (os : List (Occ m)) (hr : ∀ a,a∈roots) (ho : ∀ o,o∈os) (x : α→Bool) :
    SourcePoint R x ↔ ∃! z : Variable α m→Bool,
      SplitPoint zero R roots os z ∧ project z=x := by
  constructor
  · intro hx
    refine ⟨pull zero R x,⟨pull_point zero R roots os x hx,rfl⟩,?_⟩
    intro z hz
    rw [coherence zero R roots os hr ho z hz.1.2.1,hz.2]
  · rintro ⟨z,⟨hz,he⟩,_⟩
    rw [←he]
    exact project_point zero R roots os hr ho z hz

theorem point_totality_iff (zero : α) (R : System α m) (roots : List α)
    (os : List (Occ m)) (hr : ∀ a,a∈roots) (ho : ∀ o,o∈os) :
    (∃ x,SourcePoint R x) ↔ ∃ z,SplitPoint zero R roots os z := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨pull zero R x,pull_point zero R roots os x hx⟩
  · rintro ⟨z,hz⟩
    exact ⟨project z,project_point zero R roots os hr ho z hz⟩

#print axioms pull_term
#print axioms pull_row
#print axioms project_pull
#print axioms links_length
#print axioms links_vertices
#print axioms links_coherent
#print axioms mem_fiber_iff
#print axioms fiber_origin
#print axioms eq_edge_origin
#print axioms pull_point
#print axioms coherence
#print axioms project_point
#print axioms point_iff_unique_extension
#print axioms point_totality_iff
end ATG.PaperIVBalanced1077
