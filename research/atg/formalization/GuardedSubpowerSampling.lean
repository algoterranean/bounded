import GuardedSubpowerDiagonal

/-! The ordinary standard subpower condition, expressed entirely by
natural integer powers, remains subpower on polynomial budgets at the
actual square-host sequence. -/
namespace ATG.GuardedSubpowerDiagonal
noncomputable section

/-- Equivalent to f(u)=u^{o(1)} for a nonnegative integer time bound.
The eventual quantifier is over every fixed positive integer exponent. -/
def StandardSubpower (f : Nat→Nat) : Prop :=
  ∀ d,∃ u₀,∀ u≥u₀,(f u)^d≤u

theorem sample_constant (c : Nat) : SampleSubpower (fun _=>c) := by
  intro d
  refine ⟨4*c^d,fun t ht=>?_⟩
  change c^d≤2^(t/4)
  exact (Nat.lt_pow_self (by decide : 1<2)).le.trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

theorem sample_polynomial_budget (f : Nat→Nat) (hf : StandardSubpower f) (e : Nat) :
    SampleSubpower (fun t=>f ((2^(2*t)+2)^e)) := by
  by_cases he:e=0
  · subst e;simpa only [pow_zero] using sample_constant (f 1)
  intro d
  let K:=32*(e+1)
  obtain ⟨a,ha⟩:=hf (d*K)
  refine ⟨max a 8,fun t ht=>?_⟩
  have ht8 : 8≤t := (le_max_right _ _).trans ht
  have ht1 : 1≤t := by omega
  have htA : a≤t := (le_max_left _ _).trans ht
  let u:=(2^(2*t)+2)^e
  have htU : t≤u := by
    have h2 : t≤2^(2*t) := (Nat.lt_pow_self (by decide : 1<2)).le.trans
      (Nat.pow_le_pow_right (by decide : 0<2) (show t≤2*t by omega))
    have hpow : 2^(2*t)+2≤u := by
      change _≤(2^(2*t)+2)^e
      simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0<2^(2*t)+2) (show 1≤e by omega)
    exact h2.trans ((by omega : 2^(2*t)≤2^(2*t)+2).trans hpow)
  have hu : u≤2^((2*t+1)*e) := by
    have h2 : 2≤2^(2*t) := by
      simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤2*t by omega)
    have hh : 2^(2*t)+2≤2^(2*t+1) := by rw [pow_succ];omega
    exact (Nat.pow_le_pow_left hh e).trans_eq (pow_mul _ _ _).symm
  have hpow:=ha u (htA.trans htU)
  have hK : 0<K := by dsimp [K];omega
  have hExp : (2*t+1)*e≤(t/4)*K := by
    have ht4 : t≤4*(t/4)+3 := by omega
    have h8 : 8≤t := ht8
    have h : 2*t+1≤32*(t/4) := by omega
    dsimp [K]
    calc
      _≤(32*(t/4))*e := Nat.mul_le_mul_right _ h
      _≤(32*(t/4))*(e+1) := Nat.mul_le_mul_left _ (by omega)
      _=(t/4)*(32*(e+1)) := by ring
  have hfinal : (f u)^d≤2^(t/4) := by
    by_contra! h
    have hbad := Nat.pow_lt_pow_left h hK.ne'
    rw [←pow_mul,←pow_mul] at hbad
    exact (not_lt_of_ge ((hpow.trans hu).trans (Nat.pow_le_pow_right (by decide) hExp))) hbad
  exact hfinal

#print axioms sample_constant
#print axioms sample_polynomial_budget
end
end ATG.GuardedSubpowerDiagonal
