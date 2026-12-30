import PNP.Complexity.ClassP
import PNP.Complexity.ForwardNP.Foundations

/-! Independently replayable conventional machine step. A genuine
standard P decider for the checker plus a fixed external polynomial
certificate width supplies a genuine clocked native verifier. -/
namespace ATG.PaperII.FixedClockMachine2437
open PNP.TM PNP.Strings PNP.Complexity

structure FixedClock where
  states : Nat
  tm : TM states
  width : Polynomial
  clock : Polynomial

def bound (V : FixedClock) (x : BitString) : Nat :=
  Polynomial.eval V.clock (2*x.length+2+Polynomial.eval V.width x.length)

def accepted (V : FixedClock) (x w : BitString) : Bool :=
  (steps V.tm (initConfig V.tm (encodeSD x w)) (bound V x)).state.isAccept

theorem frozen (M : TM n) (c : Config n) (h : c.IsHalted) :
    ∀ t, steps M c t = c := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [steps_succ,ih,halted_stays h]

theorem isAccept_iff (s : MachineState n) :
    s.isAccept = true ↔ s = .halted .accept := by
  cases s with
  | running i => simp [MachineState.isAccept]
  | halted h => cases h <;> simp [MachineState.isAccept]

theorem accepted_at_total_clock (M : TM n) (a : BitString) (t : Nat)
    (hh : haltsIn M a t) :
    (steps M (initConfig M a) t).state.isAccept = true ↔ accepts M a := by
  rw [isAccept_iff]
  constructor
  · intro h
    exact ⟨t,h⟩
  · rintro ⟨j,hj⟩
    by_cases hle : j ≤ t
    · have hf := frozen M (steps M (initConfig M a) j) ⟨.accept,hj⟩ (t-j)
      rw [←steps_add,Nat.add_sub_of_le hle] at hf
      rw [hf,hj]
    · obtain ⟨s,hs⟩ := hh
      have hf := frozen M (steps M (initConfig M a) t) ⟨s,hs⟩ (j-t)
      rw [←steps_add,Nat.add_sub_of_le (by omega : t ≤ j)] at hf
      rw [hf] at hj
      exact hj

theorem ofP_fixed_clock (f : BitString → Bool) (hf : inP (fun w => f w = true))
    (p : Polynomial) :
    ∃ V : FixedClock, V.width = p ∧
      ∀ x w, w.length = Polynomial.eval p x.length →
        (accepted V x w = true ↔ f (encodeSD x w) = true) := by
  obtain ⟨n,M,hdec,q,hq⟩ := hf
  let V : FixedClock := ⟨n,M,p,q⟩
  refine ⟨V,rfl,?_⟩
  intro x w hw
  have hc : bound V x = Polynomial.eval q (encodeSD x w).length := by
    unfold bound
    rw [encodeSD_length,hw]
  unfold accepted
  rw [hc]
  exact (accepted_at_total_clock M _ _ (hq _)).trans (hdec _).2

#print axioms frozen
#print axioms isAccept_iff
#print axioms accepted_at_total_clock
#print axioms ofP_fixed_clock
end ATG.PaperII.FixedClockMachine2437
