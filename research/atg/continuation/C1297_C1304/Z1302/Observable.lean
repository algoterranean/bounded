import Std
set_option autoImplicit false
namespace Z1302

def iterate {State : Type} (step : State → State) : Nat → State → State
  | 0, x => x
  | n+1, x => step (iterate step n x)

-- Actual observation commutes with every step under a true certificate.
theorem observation_iterate {State Obs : Type}
    (step : State → State) (obsStep : Obs → Obs) (obs : State → Obs)
    (commute : ∀ c, obs (step c) = obsStep (obs c))
    (init : State) (n : Nat) :
    obs (iterate step n init) = iterate obsStep n (obs init) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate, commute, ih]

-- Same with an invariant only on genuine reachable configurations.
theorem invariant_observation_iterate {State Obs : Type}
    (step : State → State) (obsStep : Obs → Obs) (obs : State → Obs)
    (I : State → Prop) (init : State) (initial : I init)
    (preserve : ∀ c, I c → I (step c))
    (commute : ∀ c, I c → obs (step c) = obsStep (obs c))
    (n : Nat) :
    I (iterate step n init) ∧
      obs (iterate step n init) = iterate obsStep n (obs init) := by
  induction n with
  | zero => exact ⟨initial,rfl⟩
  | succ n ih =>
    constructor
    · exact preserve _ ih.1
    · simp only [iterate]
      rw [commute _ ih.1, ih.2]

-- Phase composition skeleton: fast-forwarding one phase then another
-- equals the compositional iteration of the same deterministic map.
theorem iterate_add {State : Type} (step : State → State)
    (a b : Nat) (init : State) :
    iterate step (a+b) init = iterate step b (iterate step a init) := by
  induction b with
  | zero => rfl
  | succ b ih => simp [iterate, ih]

-- Decoder of an observation gives the actual requested bit.
theorem decoded_actual {State Obs : Type}
    (step : State → State) (obsStep : Obs → Obs) (obs : State → Obs)
    (commute : ∀ c, obs (step c) = obsStep (obs c))
    (decode : Obs → Bool) (cell : State → Bool)
    (exactDecode : ∀ c, decode (obs c) = cell c)
    (init : State) (n : Nat) :
    decode (iterate obsStep n (obs init)) = cell (iterate step n init) := by
  rw [← observation_iterate step obsStep obs commute init n]
  exact exactDecode _

#print axioms observation_iterate
#print axioms invariant_observation_iterate
#print axioms iterate_add
#print axioms decoded_actual
end Z1302
