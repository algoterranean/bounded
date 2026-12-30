import Std
namespace ATG.NCO1692
/-- Exact logical transport through a genuine accepting physical trace. -/
theorem accepting_bridge {F P R : Type} (Unsat : F → Prop)
    (Proof : F → P → Prop) (Accept : F → R → Prop)
    (complete : ∀ f, Unsat f → ∃ p, Proof f p)
    (sound : ∀ f p, Proof f p → Unsat f)
    (compile : ∀ f p, Proof f p → ∃ r,Accept f r)
    (decode : ∀ f r, Accept f r → ∃ p,Proof f p) :
    ∀ f, Unsat f ↔ ∃ r,Accept f r := by
  intro f
  constructor
  · intro h
    obtain ⟨p,hp⟩ := complete f h
    exact compile f p hp
  · rintro ⟨r,hr⟩
    obtain ⟨p,hp⟩ := decode f r hr
    exact sound f p hp
/-- A nonstandard degree dominating every represented length includes
all genuine represented accepting records, no exponential word needed. -/
theorem bounded_accepting {F R U : Type} (Unsat : F → Prop)
    (Accept : F → R → Prop) (Bound : U → F → R → Prop)
    (u : U) (bridge : ∀ f,Unsat f ↔ ∃ r,Accept f r)
    (dominate : ∀ f r,Bound u f r) :
    ∀ f,Unsat f ↔ ∃ r,Accept f r ∧ Bound u f r := by
  intro f
  constructor
  · intro h
    obtain ⟨r,hr⟩ := (bridge f).mp h
    exact ⟨r,hr,dominate f r⟩
  · rintro ⟨r,hr,_⟩
    exact (bridge f).mpr ⟨r,hr⟩
/-- First disagreement of deterministic suffix tableaux is impossible. -/
theorem suffix_mismatch {C : Type} (r s : Nat → C) (i : Nat)
    (initial : r 0=s 0)
    (localStep : ∀ j, r j=s j → r (j+1)=s (j+1))
    (earlier : ∀ j<i,r j=s j) : r i=s i := by
  cases i with
  | zero => exact initial
  | succ j => exact localStep j (earlier j (Nat.lt_succ_self j))
/-- Explicit old clock shape pays for unary degree materialization. -/
theorem clock_degree_bound (d t L : Nat)
    (hlen : L=(d+1)*(t+1)+1) : d≤L := by
  have h : d+1≤(d+1)*(t+1) := by
    calc
      d+1 = (d+1)*1 := by simp
      _ ≤ (d+1)*(t+1) := Nat.mul_le_mul_left _ (by omega)
  omega

#print axioms accepting_bridge
#print axioms bounded_accepting
#print axioms suffix_mismatch
#print axioms clock_degree_bound
end ATG.NCO1692
