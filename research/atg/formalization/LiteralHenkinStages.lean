import LiteralHenkinFresh
import GuardedFullEnumeration

namespace ATG.TwoSorted
open FullFormula ATG.GuardedResourcePrograms
noncomputable section

def ConsistentContext (T : Theory) (Γ : List FullFormula) : Prop :=
  ¬Derives T Γ .falsum

theorem consistent_decide {T : Theory} {Γ : List FullFormula} (h : ConsistentContext T Γ)
    (p : FullFormula) : ConsistentContext T (p::Γ) ∨ ConsistentContext T (p.not::Γ) := by
  classical
  by_cases hp : ConsistentContext T (p::Γ)
  · exact Or.inl hp
  · right
    have hnot : Derives T Γ (.not p) := .notI (by simpa [ConsistentContext] using hp)
    intro hd
    exact h (.notE hnot (.classicalE hd))

def contextScopeBound : List FullFormula→Nat
  | []=>0
  | p::Γ=>max (fullScopeBound p) (contextScopeBound Γ)

theorem contextScope_le (Γ : List FullFormula) (p : FullFormula) (hp : p∈Γ) :
    fullScopeBound p≤contextScopeBound Γ := by
  induction Γ with
  | nil=>simp at hp
  | cons q Γ ih=>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact le_max_left _ _
    · exact (ih hp).trans (le_max_right _ _)

def witnessBound (p : FullFormula) (Γ : List FullFormula) : Nat :=
  max (fullScopeBound p) (contextScopeBound Γ)

def addWitness (p : FullFormula) (Γ : List FullFormula) : List FullFormula :=
  match p with
  | .someN q=>instN q (.var (witnessBound p Γ))::Γ
  | .someS q=>instS q (witnessBound p Γ)::Γ
  | _=>Γ

theorem addWitness_contains (p : FullFormula) (Γ : List FullFormula) :
    ∀ q∈Γ,q∈addWitness p Γ := by
  intro q hq
  cases p <;> simp [addWitness,hq]

theorem addWitness_consistent {T : Theory} (hc : ∀ p,T p→fullScoped 0 0 p)
    (Γ : List FullFormula) (p : FullFormula) (h : ConsistentContext T Γ)
    (hp : Derives T Γ p) : ConsistentContext T (addWitness p Γ) := by
  let k:=witnessBound p Γ
  have hΓ : ∀ q∈Γ,fullScoped k k q := fun q hq=>
    full_scope_checked q ((contextScope_le Γ q hq).trans (le_max_right _ _))
      ((contextScope_le Γ q hq).trans (le_max_right _ _))
  cases p with
  | someN q=>
    exact freshN_consistent hc Γ q k k hΓ
      (full_scope_checked q ((le_max_left _ _).trans (Nat.le_succ _)) (le_max_left _ _)) h hp
  | someS q=>
    exact freshS_consistent hc Γ q k k hΓ
      (full_scope_checked q (le_max_left _ _) ((le_max_left _ _).trans (Nat.le_succ _))) h hp
  | _=>exact h

/-- One actual Lindenbaum-Henkin stage: decide the enumerated formula,
    then append its fresh-variable witness if it is an admitted existential. -/
def henkinStep (T : Theory) (p : FullFormula) (Γ : List FullFormula) : List FullFormula := by
  classical
  exact if ConsistentContext T (p::Γ) then addWitness p (p::Γ) else p.not::Γ

theorem henkinStep_contains (T : Theory) (p : FullFormula) (Γ : List FullFormula) :
    ∀ q∈Γ,q∈henkinStep T p Γ := by
  intro q hq
  unfold henkinStep
  split
  · exact addWitness_contains p _ q (by simp [hq])
  · simp [hq]

theorem henkinStep_consistent {T : Theory} (hc : ∀ p,T p→fullScoped 0 0 p)
    {Γ : List FullFormula} (h : ConsistentContext T Γ) (p : FullFormula) :
    ConsistentContext T (henkinStep T p Γ) := by
  unfold henkinStep
  split
  · rename_i h
    exact addWitness_consistent hc _ p h (.hyp (by simp))
  · rename_i hn
    exact (consistent_decide h p).resolve_left hn

theorem henkinStep_decides (T : Theory) (p : FullFormula) (Γ : List FullFormula) :
    p∈henkinStep T p Γ ∨ p.not∈henkinStep T p Γ := by
  unfold henkinStep
  split
  · exact Or.inl (addWitness_contains p _ _ (by simp))
  · exact Or.inr (by simp)

def henkinStage (T : Theory) (Γ : List FullFormula) : Nat→List FullFormula
  | 0=>Γ
  | i+1=>henkinStep T (decodeFull i) (henkinStage T Γ i)

theorem henkinStage_mono (T : Theory) (Γ : List FullFormula) {i j : Nat} (hij : i≤j) :
    ∀ p∈henkinStage T Γ i,p∈henkinStage T Γ j := by
  induction hij with
  | refl=>simp
  | @step j hj ih=>exact fun p hp=>henkinStep_contains T _ _ p (ih p hp)

theorem henkinStage_consistent {T : Theory} (hc : ∀ p,T p→fullScoped 0 0 p)
    {Γ : List FullFormula} (h : ConsistentContext T Γ) (i : Nat) :
    ConsistentContext T (henkinStage T Γ i) := by
  induction i with
  | zero=>exact h
  | succ i ih=>exact henkinStep_consistent hc ih _

def HenkinSet (T : Theory) (Γ : List FullFormula) : FullFormula→Prop :=
  fun p=>∃ i,p∈henkinStage T Γ i

theorem henkin_initial (T : Theory) (Γ : List FullFormula) (p : FullFormula) (hp : p∈Γ) :
    HenkinSet T Γ p := ⟨0,hp⟩

theorem henkin_decides (T : Theory) (Γ : List FullFormula) (p : FullFormula) :
    HenkinSet T Γ p ∨ HenkinSet T Γ p.not := by
  let i:=godelFull p
  have he:=henkinStep_decides T (decodeFull i) (henkinStage T Γ i)
  rw [show decodeFull i=p from decodeFull_godel p] at he
  rcases he with hp|hp
  · exact Or.inl ⟨i+1,by simpa [henkinStage,i,decodeFull_godel] using hp⟩
  · exact Or.inr ⟨i+1,by simpa [henkinStage,i,decodeFull_godel] using hp⟩

theorem henkin_finite_stage (T : Theory) (Γ Δ : List FullFormula)
    (h : ∀ p∈Δ,HenkinSet T Γ p) : ∃ i,∀ p∈Δ,p∈henkinStage T Γ i := by
  induction Δ with
  | nil=>exact ⟨0,by simp⟩
  | cons p Δ ih=>
    obtain ⟨i,hi⟩:=h p (by simp)
    obtain ⟨j,hj⟩:=ih (fun q hq=>h q (by simp [hq]))
    refine ⟨max i j,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact henkinStage_mono T Γ (le_max_left _ _) q hi
    · exact henkinStage_mono T Γ (le_max_right _ _) q (hj q hq)

theorem henkin_finite_consistent {T : Theory} (hc : ∀ p,T p→fullScoped 0 0 p)
    {Γ : List FullFormula} (h : ConsistentContext T Γ)
    (Δ : List FullFormula) (hΔ : ∀ p∈Δ,HenkinSet T Γ p) : ConsistentContext T Δ := by
  obtain ⟨i,hi⟩:=henkin_finite_stage T Γ Δ hΔ
  exact fun hd=>henkinStage_consistent hc h i (.weakening hi hd)

theorem henkin_no_both {T : Theory} (hc : ∀ p,T p→fullScoped 0 0 p)
    {Γ : List FullFormula} (h : ConsistentContext T Γ) (p : FullFormula) :
    ¬(HenkinSet T Γ p ∧ HenkinSet T Γ p.not) := by
  rintro ⟨hp,hn⟩
  have hh : ConsistentContext T [p,p.not] := henkin_finite_consistent hc h _ (by
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl <;> assumption)
  have hd : Derives T [p,p.not] p := .hyp (by simp)
  exact hh (.notE (.hyp (by simp)) hd)

/-- The maximal set absorbs every actual finite-context derivation. -/
theorem henkin_derivation_closed {T : Theory} (hc : ∀ p,T p→fullScoped 0 0 p)
    {Γ : List FullFormula} (h : ConsistentContext T Γ) {Δ : List FullFormula}
    (hΔ : ∀ p∈Δ,HenkinSet T Γ p) {p : FullFormula} (hd : Derives T Δ p) :
    HenkinSet T Γ p := by
  rcases henkin_decides T Γ p with hp|hp
  · exact hp
  · exfalso
    have hH : ConsistentContext T (p.not::Δ) := henkin_finite_consistent hc h _
      (fun q hq=>by rcases List.mem_cons.mp hq with rfl|hq; exact hp; exact hΔ q hq)
    exact hH (.notE (.hyp (by simp)) (.weakening (by simp +contextual) hd))

end
end ATG.TwoSorted
#print axioms ATG.TwoSorted.henkinStage_consistent
#print axioms ATG.TwoSorted.henkin_decides
#print axioms ATG.TwoSorted.henkin_finite_consistent
#print axioms ATG.TwoSorted.henkin_derivation_closed
