import Product3126
namespace A3134
open A3126

structure Stage (P X L : Type) where
  δ : P→L→Option P
  act : P→L→X→Option X
  live : P→Bool
  accept : P→Bool
  alphabet : List L
  states : List (P×X)

def Certified {P X L : Type} (S : Stage P X L) : Prop :=
  (∀ p,Live S.δ (fun q=>S.accept q=true) p→S.live p=true) ∧
  Closed (trimStep S.δ S.act S.live) S.alphabet S.states

def Completed {P X L : Type} (S : Stage P X L) (a b : P×X) : Prop :=
  S.accept b.1=true ∧ ∃ ws : List L,
    (∀ l∈ws,l∈S.alphabet) ∧ run (productStep S.δ S.act) a ws=some b

theorem complete_mem {P X L : Type} (S : Stage P X L)
    (cert : Certified S) (a b : P×X) (ha : a∈S.states)
    (h : Completed S a b) : b∈S.states := by
  obtain ⟨hb,ws,hw,hr⟩:=h
  exact accepted_product_membership S.δ S.act S.live (fun p=>S.accept p=true)
    cert.1 S.alphabet S.states cert.2 a b ws ha hw hr hb

/-- A closed completed stage is not enough: actual cross-stage start
    must lie in the certified boundary relation including relevant
    retained receipt fields. Iterate this condition at every stage. -/
theorem chain_membership {P X L : Type} (st : Nat→Stage P X L)
    (B : Nat→(P×X)→(P×X)→Prop) (N : Nat)
    (cert : ∀ i<N,Certified (st i))
    (boundaryClosed : ∀ i, i+1<N → ∀ a∈(st i).states,
      (st i).accept a.1=true → ∀ b,B i a b→b∈(st (i+1)).states)
    (start finish : Nat→P×X)
    (h0 : start 0∈(st 0).states)
    (stageRun : ∀ i<N,Completed (st i) (start i) (finish i))
    (links : ∀ i,i+1<N→B i (finish i) (start (i+1))) :
    ∀ i<N,finish i∈(st i).states := by
  intro i
  induction i with
  | zero =>
    intro hi
    exact complete_mem _ (cert 0 hi) _ _ h0 (stageRun 0 hi)
  | succ i ih =>
    intro hi
    have hprev : i<N := by omega
    have ha := boundaryClosed i hi (finish i) (ih hprev)
      (stageRun i hprev).1 (start (i+1)) (links i hi)
    exact complete_mem _ (cert (i+1) hi) _ _ ha (stageRun (i+1) hi)

theorem flatMap_bound {A B : Type} (xs : List A) (f : A→List B) (K : Nat)
    (hb : ∀ x∈xs,(f x).length≤K) : (xs.flatMap f).length≤xs.length*K := by
  induction xs with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have hx:=hb x (by simp)
    have ht:=ih (fun y hy=>hb y (by simp [hy]))
    omega

/-- Exact multiplicative per-boundary expansion upper bound, before
    deduplicating. Iterating a fixed number of such stages is polynomial;
    no claim uniform for arbitrarily many stages. -/
theorem stage_menu_bound {A B C : Type} (seeds : List A)
    (localMenu : A→List B) (nextSeeds : B→List C) (P Q : Nat)
    (hP : ∀ a∈seeds,(localMenu a).length≤P)
    (hQ : ∀ b∈seeds.flatMap localMenu,(nextSeeds b).length≤Q) :
    ((seeds.flatMap localMenu).flatMap nextSeeds).length ≤ seeds.length*P*Q := by
  exact Nat.le_trans (flatMap_bound _ _ _ hQ)
    (Nat.mul_le_mul_right _ (flatMap_bound _ _ _ hP))

#print axioms complete_mem
#print axioms chain_membership
#print axioms flatMap_bound
#print axioms stage_menu_bound
end A3134
