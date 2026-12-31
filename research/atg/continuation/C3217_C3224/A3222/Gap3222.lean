import Std
namespace A3222
/-- Any actual full cutoff trace has at least its elapsed rows. -/
theorem timeout_not_short (base d cap len bound : Nat)
    (hb : 2 ≤ base) (hcap : cap = base^d)
    (physical : cap ≤ len) (short : len ≤ bound)
    (gap : bound < 2^d) : False := by
  have h := Nat.pow_le_pow_left hb d
  omega

/-- A correct external sign entails no leaf/split fault among
actual available terminal records; no premise of record totality. -/
theorem no_split_fault (truth : α → Bool) (p l r : α)
    (a b c : Bool) (hp : a = truth p) (hl : b = truth l)
    (hr : c = truth r) (split : truth p = (truth l || truth r)) :
    a = (b || c) := by rw [hp,hl,hr,split]

theorem no_leaf_fault (truth : α → Bool) (f : α)
    (s : Bool) (h : s = truth f) : ¬ s ≠ truth f := by simp [h]

/-- Ambient timely terminal does not make a record physically
available inside an explicit length cut. -/
theorem omitted_timely {Z : Type} (Q : Z → Prop) (len : Z → Nat)
    (elapsed cap budget : Nat)
    (timely : elapsed ≤ cap) (long : budget < elapsed)
    (physical : ∀ z, Q z → elapsed ≤ len z) :
    ∀ z, len z ≤ budget → ¬ Q z := by
  intro z h hq
  have hlen := physical z hq
  omega

/-- Explicit logical failure of replacing all-record existence by
absence of an admitted fault, even when ambient terminal exists. -/
theorem no_fault_not_total :
    ∃ (existsTerminal localFault : Bool → Prop),
      (∀ x, ¬localFault x) ∧ (∃ x, ¬existsTerminal x) := by
  exact ⟨fun x => x = false,fun _ => False,fun _ h => h,⟨true,by decide⟩⟩

#print axioms timeout_not_short
#print axioms no_split_fault
#print axioms no_leaf_fault
#print axioms omitted_timely
#print axioms no_fault_not_total
end A3222
