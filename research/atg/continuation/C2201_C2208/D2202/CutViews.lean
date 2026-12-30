import Std
namespace D2202

-- Source-specific finite observer. A row-local source term is represented
-- by an arbitrary tree of observations of a *fixed shared column-only
-- catalog*. The actual source/observer agreement is a separate obligation.
inductive View (K V O : Type) where
  | done : O → View K V O
  | ask : K → (V → View K V O) → View K V O

def run {K V O : Type} (oracle : K→V) : View K V O → O × List (K×V)
  | .done a => (a,[])
  | .ask j f =>
    let v:=oracle j
    let p:=run oracle (f v)
    (p.1,(j,v)::p.2)

def agrees {K V : Type} (oracle : K→V) (p : List (K×V)) : Prop :=
  ∀ x∈p, oracle x.1=x.2

theorem run_self {K V O : Type} (oracle : K→V) (w : View K V O) :
    agrees oracle (run oracle w).2 := by
  induction w with
  | done => simp [run,agrees]
  | ask j f ih =>
    intro x hx
    change x∈(j,oracle j)::(run oracle (f (oracle j))).2 at hx
    rcases List.mem_cons.mp hx with he|he
    · rw [he]
    · exact ih (oracle j) x he

-- Actual replacement property, even when the next observable address
-- depends on all previously observed values. No enumeration of paths.
theorem run_replace {K V O : Type} (a b : K→V) (w : View K V O)
    (h : agrees b (run a w).2) : run b w=run a w := by
  induction w with
  | done => rfl
  | ask j f ih =>
    have hj : b j=a j := h (j,a j) (by simp [run])
    have hr : agrees b (run a (f (a j))).2 := by
      intro x hx
      exact h x (by simp [run,hx])
    simp only [run,hj,ih (a j) hr]

-- Named source cuts/lets are substitution of continuations. Reusing the
-- named local value does not charge for a new column observation here.
def bind {K V A B : Type} (w : View K V A) (k : A→View K V B) : View K V B :=
  match w with
  | .done a => k a
  | .ask j f => .ask j (fun v=>bind (f v) k)

theorem run_bind {K V A B : Type} (oracle : K→V) (w : View K V A)
    (k : A→View K V B) :
    run oracle (bind w k)=
      ((run oracle (k (run oracle w).1)).1,
       (run oracle w).2++(run oracle (k (run oracle w).1)).2) := by
  induction w with
  | done => rfl
  | ask j f ih => simp [bind,run,ih (oracle j)]

-- Pattern equality forgets order AND repeated reads. Compatibility is
-- exactly preserved when unordered observation-membership agrees.
def samePattern {K V : Type} (p q : List (K×V)) : Prop := ∀ x, x∈p ↔ x∈q

theorem agrees_pattern {K V : Type} (oracle : K→V) (p q : List (K×V))
    (h : samePattern p q) : agrees oracle p ↔ agrees oracle q := by
  constructor
  · intro hp x hx; exact hp x ((h x).mpr hx)
  · intro hq x hx; exact hq x ((h x).mp hx)

theorem run_pattern_replace {K V O : Type} (a b : K→V) (w : View K V O)
    (p : List (K×V)) (h : samePattern p (run a w).2)
    (hb : agrees b p) : run b w=run a w :=
  run_replace a b w ((agrees_pattern b _ _ h).mp hb)

-- Actual replay rectangle: fix one canonical pattern and a reference
-- column extending it. Any compatible column produces the same output
-- (and same ordered trace for this row). Row dependence of tree is free.
theorem replay_rectangle {K V O R C : Type} (tree : R→View K V O)
    (obs : C→K→V) (ref : C) (r : R) (c : C) (p : List (K×V))
    (hrow : samePattern p (run (obs ref) (tree r)).2)
    (hcol : agrees (obs c) p) :
    run (obs c) (tree r)=run (obs ref) (tree r) :=
  run_pattern_replace (obs ref) (obs c) (tree r) p hrow hcol

-- A nondeterministic receipt may supply arbitrary extra row-local proof
-- data. If the verifier is sound uniformly for every compatible column,
-- exact diagonal soundness forces that receipt's view to identify its
-- column uniquely.
theorem diagonal_view_unique {K V T Cert : Type} (obs : T→K→V)
    (p : T→List (K×V)) (c : T→Cert)
    (check : T→Cert→Prop)
    (hdiag : ∀ t, check t (c t))
    (hsound : ∀ s t w, check s w → agrees (obs t) (p s) → s=t)
    (hown : ∀ t, agrees (obs t) (p t))
    (s t : T) (hs : samePattern (p s) (p t)) : s=t := by
  exact hsound s t (c s) (hdiag s) ((agrees_pattern (obs t) _ _ hs).mpr (hown t))

-- Stronger actual distinction: on the complete tag cube a single missed
-- bit can be toggled without changing any of the used observations.
theorem missing_bit_flip {n : Nat} (a : Fin n→Bool) (j : Fin n)
    (p : List (Fin n×Bool)) (hown : agrees a p)
    (hmiss : ∀ x∈p, x.1≠j) :
    ∃ b : Fin n→Bool, b≠a ∧ agrees b p := by
  let b : Fin n→Bool := fun i=>if i=j then !a i else a i
  refine ⟨b,?_,?_⟩
  · intro he
    have hh := congrFun he j
    simp [b] at hh
  · intro x hx
    simp only [b,if_neg (hmiss x hx)]
    exact hown x hx

theorem full_cube_observe_all {n : Nat} (w : View (Fin n) Bool Bool)
    (a : Fin n→Bool) (ha : (run a w).1=true)
    (hsound : ∀ b, (run b w).1=true → b=a) (j : Fin n) :
    ∃ x∈(run a w).2, x.1=j := by
  apply Classical.byContradiction
  intro h
  have hm : ∀ x∈(run a w).2, x.1≠j := by
    intro x hx hj
    exact h ⟨x,hx,hj⟩
  obtain ⟨b,hne,hagr⟩ := missing_bit_flip a j _ (run_self a w) hm
  exact hne (hsound b (by rw [run_replace a b w hagr]; exact ha))

#print axioms run_self
#print axioms run_replace
#print axioms run_bind
#print axioms agrees_pattern
#print axioms run_pattern_replace
#print axioms replay_rectangle
#print axioms diagonal_view_unique
#print axioms missing_bit_flip
#print axioms full_cube_observe_all
end D2202
