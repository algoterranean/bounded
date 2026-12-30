import Std

namespace AffineWidth2683

/-- Elimination of a Boolean pivot. P and N are the residual-clause
truth values after removing the positive/negative pivot respectively.
The resolvent condition gives satisfaction extension; tautological
resolvents are covered because their union is always true. -/
theorem pivot_extend {I J : Type} (P : I→Prop) (N : J→Prop)
    (res : ∀ i j,P i ∨ N j) :
    ∃ x : Bool, (∀ i,x=true ∨ P i) ∧ (∀ j,x=false ∨ N j) := by
  classical
  by_cases h : ∃ i,¬ P i
  · obtain ⟨i,hi⟩ := h
    exact ⟨true, fun _=>Or.inl rfl, fun j => (res i j).elim
      (fun hp=>False.elim (hi hp)) (fun hn=>Or.inr hn)⟩
  · refine ⟨false,?_,fun _=>Or.inl rfl⟩
    intro i
    apply Or.inr
    apply Classical.byContradiction
    exact fun hi=>h ⟨i,hi⟩

theorem ordinary_resolvent_sound {P Q : Prop} (x : Bool)
    (a : x=true ∨ P) (b : x=false ∨ Q) : P ∨ Q := by
  cases x
  · exact Or.inl (a.resolve_left (by decide))
  · exact Or.inr (b.resolve_left (by decide))

/-- Canonical non-tautological clause on w named variables has three
states per variable. Explicit list of all sign/absence vectors. -/
def ternary : Nat→List (List Nat)
  | 0 => [[]]
  | n+1 => (ternary n).map (0::·) ++ (ternary n).map (1::·) ++ (ternary n).map (2::·)

theorem ternary_length (n : Nat) : (ternary n).length=3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ternary,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem ternary_cover (xs : List Nat) (h : ∀ x∈xs,x<3) :
    xs∈ternary xs.length := by
  induction xs with
  | nil => simp [ternary]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    have v : x=0 ∨ x=1 ∨ x=2 := by omega
    rcases v with h0|h1|h2
    · subst x
      simp only [List.length_cons,ternary,List.mem_append,List.mem_map]
      exact Or.inl (Or.inl ⟨xs,hxs,rfl⟩)
    · subst x
      simp only [List.length_cons,ternary,List.mem_append,List.mem_map]
      exact Or.inl (Or.inr ⟨xs,hxs,rfl⟩)
    · subst x
      simp only [List.length_cons,ternary,List.mem_append,List.mem_map]
      exact Or.inr ⟨xs,hxs,rfl⟩

/-- Boolean parity verification rather than opaque rank. -/
def par : List Bool→Bool
  | [] => false
  | x::xs => Bool.xor x (par xs)

theorem par_append (xs ys : List Bool) :
    par (xs++ys)=Bool.xor (par xs) (par ys) := by
  induction xs with
  | nil => simp [par,Bool.xor]
  | cons x xs ih =>
    simp only [List.cons_append,par,ih]
    cases x <;> cases par xs <;> cases par ys <;> rfl

theorem par_perm {xs ys : List Bool} (h : xs.Perm ys) :
    par xs=par ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [par,ih]
  | swap x y l => simp only [par]; cases x <;> cases y <;> cases par l <;> rfl
  | trans h1 h2 i1 i2 => exact i1.trans i2

theorem pair_zero (bs : List Bool) :
    par (bs.flatMap fun b=>[b,b])=false := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons,par_append,ih]
    cases b <;> rfl

theorem combine_rows (rows : List (List Bool)) :
    par rows.flatten=par (rows.map par) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatten_cons,par_append,List.map_cons,par,ih]

/-- Exact GF(2) unsatisfiability certificate: the selected row
occurrences pair off, but XOR of their asserted constants is 1. -/
theorem affine_certificate_unsat (rows : List (List Bool)) (pairValues : List Bool)
    (zero : rows.flatten.Perm (pairValues.flatMap fun b=>[b,b]))
    (one : par (rows.map par)=true) : False := by
  have h := par_perm zero
  rw [pair_zero] at h
  rw [←combine_rows] at one
  simp [h] at one

/-- Abstract local gluing: if each local variable occurrence agrees
with any other occurrence of that variable, one global valuation
realizes the given sections. Tree running-intersection ensures the
premise from matching adjacent separators (external). -/
theorem glue {I V : Type} (occ : I→V→Prop) (u : I→V→Bool)
    (agree : ∀ i j v,occ i v→occ j v→u i v=u j v) :
    ∃ g : V→Bool, ∀ i v,occ i v→g v=u i v := by
  classical
  let g : V→Bool := fun v => if h : ∃ i,occ i v then
    u (Classical.choose h) v else false
  refine ⟨g,?_⟩
  intro i v hi
  have h : ∃ j,occ j v := ⟨i,hi⟩
  simp only [g,dif_pos h]
  exact agree (Classical.choose h) i v (Classical.choose_spec h) hi

/-- A proved common syndrome factorization preserves all actual row
outputs when the independent basis syndrome is fixed. -/
theorem syndrome_factor_equal {X S R : Type} (basis : X→S)
    (rows : X→R→Bool) (factor : S→R→Bool)
    (factor_correct : ∀ x i,rows x i=factor (basis x) i)
    (x y : X) (h : basis x=basis y) : ∀ i,rows x i=rows y i := by
  intro i
  rw [factor_correct,factor_correct,h]

/-- A common actual preimage, not separately chosen local preimages,
is sufficient to glue the independent private sections. -/
theorem quotient_glue {X S I W : Type} (basis : X→S) (s : S)
    (sectionOK : I→S→W→Prop)
    (pre : ∃ x,basis x=s) (loc : ∀ i,∃ w,sectionOK i s w) :
    ∃ x : X, ∃ ws : I→W, basis x=s ∧ ∀ i,sectionOK i (basis x) (ws i) := by
  classical
  obtain ⟨x,hx⟩ := pre
  refine ⟨x,fun i=>Classical.choose (loc i),hx,?_⟩
  intro i
  rw [hx]
  exact Classical.choose_spec (loc i)

theorem quotient_failure {X S I W : Type} (basis : X→S) (s : S)
    (sectionOK : I→S→W→Prop)
    (unsat : ¬ ∃ x : X, ∃ ws : I→W, basis x=s ∧ ∀ i,sectionOK i (basis x) (ws i)) :
    (¬∃ x,basis x=s) ∨ ∃ i,¬∃ w,sectionOK i s w := by
  classical
  by_cases h : ∃ x,basis x=s
  · right
    apply Classical.byContradiction
    intro hno
    apply unsat
    apply quotient_glue basis s sectionOK h
    intro i
    apply Classical.byContradiction
    intro hn
    exact hno ⟨i,hn⟩
  · exact Or.inl h

#print axioms syndrome_factor_equal
#print axioms quotient_glue
#print axioms quotient_failure
#print axioms pivot_extend
#print axioms ordinary_resolvent_sound
#print axioms ternary_length
#print axioms ternary_cover
#print axioms par_append
#print axioms par_perm
#print axioms pair_zero
#print axioms combine_rows
#print axioms affine_certificate_unsat
#print axioms glue
end AffineWidth2683
