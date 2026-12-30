import Std
namespace Gap2659
/-- Exact hard predicate: validity plus no short actual proof. -/
def Hard {F P : Type} (Val : F → Prop) (Check : F → P → Prop)
    (len : F → Nat) (plen : P → Nat) (c : Nat) (f : F) : Prop :=
  Val f ∧ ∀ p, plen p ≤ (len f)^c → ¬ Check f p

theorem roster_parallel_exact {F P : Type} (Val : F → Prop) (Check : F → P → Prop)
    (len : F → Nat) (plen : P → Nat) (c : Nat) (n : Nat)
    (roster : List F) (neg proof : F → Bool)
    (nv : ∀ f, neg f = false ↔ Val f)
    (pv : ∀ f, proof f = true ↔ ∃ p, plen p ≤ (len f)^c ∧ Check f p)
    (f : F) (hf : f ∈ roster) (hsize : n ≤ len f)
    (hneg : neg f = false) (hproof : proof f = false) :
    f ∈ roster ∧ n ≤ len f ∧ Hard Val Check len plen c f := by
  refine ⟨hf,hsize,(nv f).mp hneg,?_⟩
  intro p hp hc
  have hh := (pv f).mpr ⟨p,hp,hc⟩
  simp [hproof] at hh

theorem hard_row_accepted {F P : Type} (Val : F → Prop) (Check : F → P → Prop)
    (len : F → Nat) (plen : P → Nat) (c : Nat) (f : F)
    (neg proof : F → Bool)
    (nv : ∀ f, neg f = false ↔ Val f)
    (pv : ∀ f, proof f = true ↔ ∃ p, plen p ≤ (len f)^c ∧ Check f p)
    (h : Hard Val Check len plen c f) : neg f = false ∧ proof f = false := by
  refine ⟨(nv f).mpr h.1,?_⟩
  cases he : proof f
  · rfl
  · obtain ⟨p,hp,hc⟩ := (pv f).mp he
    exact False.elim (h.2 p hp hc)

theorem gap_impossible {F : Type} (Hard : F → Prop) (len : F → Nat)
    (a b : Nat)
    (gap : ∀ f, a ≤ len f → len f ≤ b → ¬ Hard f)
    (f : F) (h₁ : a ≤ len f) (h₂ : len f ≤ b) : ¬ Hard f :=
  gap f h₁ h₂

/-- Longer proof requirements can force hardness without making any
claim about truth, computational hardness, or the EF checker. -/
theorem padded_hard {F P : Type} (Val : F → Prop) (Check : F → P → Prop)
    (len : F → Nat) (plen : P → Nat) (f : F) (c B : Nat)
    (hv : Val f) (hcap : (len f)^c < B)
    (pad : ∀ p, Check f p → B ≤ plen p) :
    Hard Val Check len plen c f :=
  ⟨hv, fun p hp hc => Nat.not_lt_of_ge (Nat.le_trans (pad p hc) hp) hcap⟩

/-- If an eventual hard-output generator is limited to physical
length n^d, a cofinal gap at that rate defeats it regardless of oracle. -/
theorem recurrent_gaps_no_generator {F : Type} (Hard : F → Prop) (len : F → Nat)
    (d : Nat) (g : Nat → F) (N : Nat)
    (gap : ∀ k, ∃ n, k ≤ n ∧ ∀ f, n ≤ len f → len f ≤ n^d → ¬ Hard f)
    (success : ∀ n, N ≤ n → n ≤ len (g n) ∧ len (g n) ≤ n^d ∧ Hard (g n)) : False := by
  obtain ⟨n,hn,h⟩ := gap N
  obtain ⟨ha,hb,hc⟩ := success n hn
  exact h (g n) ha hb hc

/-- A joint paid NP certificate of all bad rows is exactly the
conjunction of their individual bad certificates. Finite roster size
and physical bounds are in the external argument. -/
theorem joint_bad {F P : Type} (bad : F → P → Prop) (rows : List F) :
    (∃ cert : ∀ _i : Fin rows.length, P,
       ∀ i, bad (rows.get i) (cert i)) ↔
    ∀ i : Fin rows.length, ∃ p, bad (rows.get i) p := by
  constructor
  · rintro ⟨cert,h⟩ i
    exact ⟨cert i,h i⟩
  · intro h
    exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

/-- A true-prefix/false-next boundary selects an actual nonbad row.
The joint query checks all previous bad witnesses, not their tautness. -/
theorem failed_append {F P : Type} (bad : F → P → Prop)
    (rows : List F) (f : F)
    (hprefix : ∀ x ∈ rows, ∃ p, bad x p)
    (failure : ¬ ∀ x ∈ rows ++ [f], ∃ p, bad x p) :
    ¬ ∃ p,bad f p := by
  intro hf
  apply failure
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact hprefix x h
  · have hh : x=f := List.mem_singleton.mp h
    simpa [hh] using hf

#print axioms joint_bad
#print axioms failed_append
#print axioms roster_parallel_exact
#print axioms hard_row_accepted
#print axioms gap_impossible
#print axioms padded_hard
#print axioms recurrent_gaps_no_generator
end Gap2659
