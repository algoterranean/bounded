import Std
namespace R2897
-- p=A/B, grid q=j/(2k); cross-scaled error bounds give
-- |p-q| ≤ 3/(4k) without any assumption about ambiguous answers.
theorem grid_error (X Y B : Nat)
    (high : Y≤X+B) (nextLow : X≤Y+3*B) :
    X≤Y+4*B ∧ Y≤X+4*B := by omega

theorem grid_endpoint (X Y B : Nat) (h : X≤Y)
    (high : Y≤X+B) : X≤Y+4*B ∧ Y≤X+4*B := by omega

-- A finite coherent table of correct approximate oracle replies
-- extends to a total correct oracle (use the exact fallback elsewhere).
theorem coherent_extend {X Y : Type} (T : X→Option Y)
    (Correct : X→Y→Prop) (exactOracle : X→Y)
    (he : ∀ x,Correct x (exactOracle x))
    (hc : ∀ x y,T x=some y→Correct x y) :
    ∃ O : X→Y,(∀ x,Correct x (O x)) ∧
      (∀ x y,T x=some y→O x=y) := by
  refine ⟨fun x=>(T x).getD (exactOracle x),?_,?_⟩
  · intro x
    cases h:T x with
    | none=>simpa [h] using he x
    | some y=>simpa [h] using hc x y h
  · intro x y h
    simp [h]

-- Public finite sample bank: membership test accepts all bank entries.
def accepts {X : Type} [DecidableEq X] (bank : List X) (x : X) : Bool :=
  decide (x∈bank)
theorem public_samples_accept {X : Type} [DecidableEq X] (bank : List X) :
    ∀ x∈bank, accepts bank x=true := by
  intro x hx
  simp [accepts,hx]

theorem bank_bad_quarter (b U : Nat)
    (h : 4*b≤U) (hu : 0<U) :
    U-b>0 ∧ 2*(U-b)>U := by omega

-- Logarithmic time budgets under any fixed finite number of
-- quasipolynomial source evaluations: each stage can dominate
-- any fixed polynomial of previous exponents.
def scale (N e : Nat) := N^e
theorem scale_step (N e k : Nat) :
    scale N (e*(k+1))= (scale N e)^k * scale N e := by
  simp [scale,Nat.mul_succ,Nat.pow_add,Nat.pow_mul]
theorem scale_slack (N e k : Nat) (hN : 1<N) (he : 0<e) :
    (scale N e)^k < scale N (e*(k+1)) := by
  rw [scale_step]
  have hn : 1<N^e := Nat.one_lt_pow (by omega) hN
  have hp : 0<(scale N e)^k := Nat.pow_pos (Nat.pow_pos (by omega))
  unfold scale
  simpa using Nat.mul_lt_mul_of_pos_left hn hp

#print axioms grid_error
#print axioms grid_endpoint
#print axioms coherent_extend
#print axioms public_samples_accept
#print axioms bank_bad_quarter
#print axioms scale_step
#print axioms scale_slack
end R2897
