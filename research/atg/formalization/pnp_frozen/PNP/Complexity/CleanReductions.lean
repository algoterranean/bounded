import PNP.TM.CleanTransducer
import PNP.Complexity.Reductions

/-! Actual fresh-tape transducers imply the historical preimage-closure
reduction interface, by composing the transducer with the deciding machine. -/
namespace PNP.Complexity
open PNP.Strings PNP.TM PNP.Problems

theorem cleanPolyTimeFunction_polyTimeComputable {f : BitString → BitString}
    (hf : CleanPolyTimeFunction f) : polyTimeComputable f := by
  obtain ⟨r, hr⟩ := polyTimeFunction_output_length hf.polyTimeFunction
  obtain ⟨n, M, p, hp⟩ := hf
  intro L ⟨m, D, hD, q, hq⟩
  let bound := Polynomial.add p (Polynomial.compose q r)
  have run (input : BitString) :
      ∃ k, k ≤ Polynomial.eval bound input.length ∧ ∃ result tape,
        steps (seq M D) (initConfig (seq M D) input) k = ⟨.halted result, tape⟩ ∧
        (result = .accept ↔ L (f input)) := by
    obtain ⟨j, hj, t, ht, he⟩ := hp input
    obtain ⟨result, hs⟩ := hq (f input)
    have hd : steps D (initConfig D (f input)) (Polynomial.eval q (f input).length) =
        ⟨.halted result, (steps D (initConfig D (f input)) (Polynomial.eval q (f input).length)).tape⟩ := by
      rw [← hs]
    obtain ⟨u, hu, _⟩ := run_of_tapeEquiv D he hd
    obtain ⟨k, hk, hv⟩ := seq_bounded_runs M D _ _ _ j (Polynomial.eval q (f input).length) result ht hu
    refine ⟨k, ?_, result, u, hv, ?_⟩
    · have hlen := Polynomial.eval_mono q (hr input)
      simp only [bound, Polynomial.eval_add, Polynomial.eval_compose]
      omega
    · constructor
      · intro ha
        exact (hD (f input)).2.mp ⟨Polynomial.eval q (f input).length, by rw [hs, ha]⟩
      · intro hL
        obtain ⟨a, ha⟩ := (hD (f input)).2.mpr hL
        have heq := steps_eq_of_halted (M := D) ⟨result, hs⟩ ⟨.accept, ha⟩
        have hstate := congrArg Config.state heq
        rw [hs, ha] at hstate
        exact MachineState.halted.inj hstate
  refine ⟨n + m, seq M D, ?_, bound, ?_⟩
  · intro input
    obtain ⟨k, _, result, tape, ht, he⟩ := run input
    refine ⟨⟨k, result, congrArg Config.state ht⟩, ?_⟩
    constructor
    · rintro ⟨j, hj⟩
      have heq := steps_eq_of_halted (M := seq M D) ⟨result, congrArg Config.state ht⟩ ⟨.accept, hj⟩
      have hs := congrArg Config.state heq
      rw [ht, hj] at hs
      exact he.mp (MachineState.halted.inj hs)
    · intro hL
      exact ⟨k, by rw [ht]; exact congrArg MachineState.halted (he.mpr hL)⟩
  · intro input
    obtain ⟨k, hk, result, tape, ht, _⟩ := run input
    have hh : (steps (seq M D) (initConfig (seq M D) input) k).IsHalted :=
      ⟨result, congrArg Config.state ht⟩
    have hb : Polynomial.eval bound input.length = k + (Polynomial.eval bound input.length - k) := by omega
    change (steps (seq M D) (initConfig (seq M D) input) (Polynomial.eval bound input.length)).IsHalted
    rw [hb, steps_add, steps_of_halted hh]
    exact hh

end PNP.Complexity
