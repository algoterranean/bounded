import NativeRestrict2730
namespace D2738
open Finset Classical
open D2562 D2626 D2722 D2730
noncomputable section
set_option maxHeartbeats 2000000

-- Exact three ordinary Tseitin clauses for z ↔ a∧b.
def andCNF (a b z : Bool) : Bool :=
  (!z || a) && (!z || b) && (z || !a || !b)

theorem gate_cnf_exact (a b z : Bool) :
    andCNF a b z = true ↔ z = (a && b) := by
  cases a <;> cases b <;> cases z <;> decide

def gateMux (s bound a : Nat) : Prop :=
  ∃ i, i<bound ∧ i=a ∧ bitAt s i=1

theorem mux_exact_on_earlier (s bound a : Nat) (ha : a<bound) :
    gateMux s bound a ↔ bitAt s a=1 := by
  constructor
  · intro ⟨i,_,he,h⟩;simpa [he] using h
  · intro h;exact ⟨a,ha,rfl,h⟩

theorem mux_exact_actual (n g c x j a : Nat) (hj : j≤g.size) :
    gateMux (gateState n g c x j) (n.size+j) a ↔
    bitAt (gateState n g c x j) a=1 := by
  by_cases h:a<n.size+j
  · exact mux_exact_on_earlier _ _ _ h
  · unfold gateMux
    have hz := original_future_zero n g c x j a hj (by omega)
    rw [hz]
    constructor
    · intro ⟨i,hi,he,_⟩;omega
    · intro he;omega

-- Literal actual gate output equals NAND of the two selector/mux
-- relations; malformed unavailable parents are exactly zero.
theorem native_mux_gate (n g c x j : Nat) (hj : j<g.size) :
    bitAt (gateState n g c x (j+1)) (n.size+j)=1 ↔
       ¬ (gateMux (gateState n g c x j) (n.size+j)
            (wireIndex (n.size+g.size).size c (2*j)) ∧
          gateMux (gateState n g c x j) (n.size+j)
            (wireIndex (n.size+g.size).size c (2*j+1))) := by
  rw [gate_wire_semantics n g c x j _ hj (by omega),if_pos rfl]
  rw [mux_exact_actual _ _ _ _ _ _ hj.le,mux_exact_actual _ _ _ _ _ _ hj.le]
  unfold D2626.nand
  let a := bitAt (gateState n g c x j) (wireIndex (n.size+g.size).size c (2*j))
  let b := bitAt (gateState n g c x j) (wireIndex (n.size+g.size).size c (2*j+1))
  change (if a*b=0 then 1 else 0)=1 ↔ ¬(a=1 ∧ b=1)
  have ha : a=0 ∨ a=1 := by have := bitAt_le (gateState n g c x j) (wireIndex (n.size+g.size).size c (2*j)); omega
  have hb : b=0 ∨ b=1 := by have := bitAt_le (gateState n g c x j) (wireIndex (n.size+g.size).size c (2*j+1)); omega
  rcases ha with h|h <;> rcases hb with e|e <;> simp [h,e]

-- Target proof checkers with literal refutation soundness cannot accept
-- on genuine actual native samples, including arbitrary provided hints.
theorem actual_sound_negative (t n g : Nat) {A : Type}
    (R : Fin (2^t.size) → A → Prop)
    (sound : ∀ y a, R y a → ∀ c : Fin (codeCap n g), actualMap t n g c ≠ y)
    (c : Fin (codeCap n g)) (a : A) :
    ¬ R (actualMap t n g c) a := by
  intro h; exact sound _ _ h c rfl

#print axioms gate_cnf_exact
#print axioms mux_exact_on_earlier
#print axioms mux_exact_actual
#print axioms native_mux_gate
#print axioms actual_sound_negative
end
end D2738
