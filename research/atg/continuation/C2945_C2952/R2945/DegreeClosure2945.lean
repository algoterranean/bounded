import Std
namespace R2945

-- Exact degree-stratified proof closure: multiplication allowed only
-- when the resulting polynomial remains within the degree bound.
inductive PC {P : Type} (A : P→Prop) (add : P→P→P)
    (mul : Nat→P→P) (bounded : P→Prop) : P→Prop where
  | ax {p} : A p → bounded p → PC A add mul bounded p
  | sum {p q} : PC A add mul bounded p → PC A add mul bounded q →
      bounded (add p q) → PC A add mul bounded (add p q)
  | times {p} (i : Nat) : PC A add mul bounded p →
      bounded (mul i p) → PC A add mul bounded (mul i p)

theorem closure_complete {P : Type} {A : P→Prop} {add : P→P→P}
    {mul : Nat→P→P} {bounded : P→Prop} (R : P→Prop)
    (ax : ∀ p,A p→bounded p→R p)
    (sum : ∀ p q,R p→R q→bounded (add p q)→R (add p q))
    (times : ∀ i p,R p→bounded (mul i p)→R (mul i p))
    {p : P} (h : PC A add mul bounded p) : R p := by
  induction h with
  | ax hA hb=>exact ax _ hA hb
  | sum hp hq hb ip iq=>exact sum _ _ ip iq hb
  | times i hp hb ih=>exact times i _ ih hb

-- F2 coefficient-vector pivot argument. Index order is degree-first.
-- Every echelon combination has a unique largest selected pivot,
-- so lower-degree combinations use only rows in that degree range.
abbrev Row := Nat→Bool
def evalXor (rs : List Row) (p : Nat) : Bool :=
    rs.foldl (fun a r=>a != r p) false
def pivot (r : Row) (p : Nat) : Prop :=
    r p=true ∧ ∀ q,p<q→r q=false

theorem fold_zero (rs : List Row) (p : Nat) (a : Bool)
    (h : ∀ r∈rs,r p=false) :
    rs.foldl (fun a r=>a != r p) a=a := by
  induction rs generalizing a with
  | nil=>rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    have hr := h r (by simp)
    rw [hr]
    rw [show (a != false)=a by cases a <;> rfl]
    exact ih a (fun z hz=>h z (by simp [hz]))

theorem max_pivot_survives (r : Row) (rs : List Row) (p : Nat)
    (hr : pivot r p) (h : ∀ s∈rs,∃ q, q<p ∧ pivot s q) :
    evalXor (r::rs) p=true := by
  unfold evalXor
  simp only [List.foldl_cons,hr.1]
  have hz : ∀ s∈rs,s p=false := by
    intro s hs
    obtain ⟨q,hq,hp⟩ := h s hs
    exact hp.2 p hq
  exact fold_zero rs p true hz

theorem low_degree_no_high_pivot (r : Row) (rs : List Row) (p d : Nat)
    (hr : pivot r p) (h : ∀ s∈rs,∃ q,q<p ∧ pivot s q)
    (bounded : ∀ q,d<q→evalXor (r::rs) q=false) : p≤d := by
  by_cases hp : d<p
  · have ht := max_pivot_survives r rs p hr h
    rw [bounded p hp] at ht
    contradiction
  · omega

#print axioms closure_complete
#print axioms fold_zero
#print axioms max_pivot_survives
#print axioms low_degree_no_high_pivot
end R2945
