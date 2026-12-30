import PaperII
namespace ATG.PaperII.Range2886

/-- Children in the half range guarantee no modular alias. -/
theorem lift_sum (p a b c k : Nat) (hp : 2^(k+1)<p)
    (ha : a≤2^k) (hb : b≤2^k) (hc : c=(a+b)%p) :
    c=a+b ∧ c≤2^(k+1) := by
  have hs : a+b≤2^(k+1) := by rw [Nat.pow_succ]; omega
  have hh : a+b<p := Nat.lt_of_le_of_lt hs hp
  rw [Nat.mod_eq_of_lt hh] at hc
  exact ⟨hc,hc ▸ hs⟩

/-- Backwards range induction on symbolic Boolean prefix. -/
theorem range_of_verified (n p : Nat) (C : Word → Nat)
    (hp : 2^n<p)
    (leaf : ∀ w, w.length=n → C w≤1)
    (step : ∀ w, w.length<n → C w=(C (w++[false])+C (w++[true]))%p) :
    ∀ k w, w.length+k=n → C w≤2^k := by
  intro k
  induction k with
  | zero =>
    intro w hw
    simp at hw
    simpa using leaf w hw
  | succ k ih =>
    intro w hw
    have hlen : w.length<n := by omega
    have hpf : (w++[false]).length + k=n := by simp; omega
    have hpt : (w++[true]).length + k=n := by simp; omega
    have hs : k+1≤n := by omega
    have hpow : 2^(k+1)<p := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hs) hp
    exact (lift_sum p _ _ _ k hpow (ih _ hpf) (ih _ hpt) (step w hlen)).2

theorem sum_of_verified (n p : Nat) (C : Word → Nat)
    (hp : 2^n<p)
    (leaf : ∀ w, w.length=n → C w≤1)
    (step : ∀ w, w.length<n → C w=(C (w++[false])+C (w++[true]))%p)
    (w : Word) (hw : w.length<n) :
    C w=C (w++[false])+C (w++[true]) := by
  let k := n-w.length-1
  have hf : (w++[false]).length+k=n := by simp [k]; omega
  have ht : (w++[true]).length+k=n := by simp [k]; omega
  have hk : k+1≤n := by dsimp [k]; omega
  have hp' := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) hk) hp
  exact (lift_sum p _ _ _ k hp' (range_of_verified n p C hp leaf step _ _ hf)
    (range_of_verified n p C hp leaf step _ _ ht) (step w hw)).1

/-- Forward zero propagation after deriving all range facts. -/
theorem zero_along (n : Nat) (C : Word → Nat)
    (step : ∀ w, w.length<n → C w=C (w++[false])+C (w++[true])) :
    ∀ w t, w.length+t.length≤n → C w=0 → C (w++t)=0 := by
  intro w t
  induction t generalizing w with
  | nil => simp
  | cons b bs ih =>
    intro hn hz
    have hlen : w.length<n := by simp at hn; omega
    have hh := step w hlen
    have hchild : C (w++[b])=0 := by cases b <;> omega
    have hnext : (w++[b]).length+bs.length≤n := by simp at hn ⊢; omega
    simpa [List.append_assoc] using ih (w++[b]) hnext hchild

theorem verified_rejects_raw (F : Word) (n p : Nat) (C : Word → Nat)
    (hp : 2^n<p) (root : C []=0)
    (leaf : ∀ w, w.length=n → C w=if RawParser.verify F (w++[true]) then 1 else 0)
    (step : ∀ w, w.length<n → C w=(C (w++[false])+C (w++[true]))%p) :
    ∀ w, w.length=n → RawParser.verify F (w++[true])=false := by
  intro w hw
  have hl : ∀ w, w.length=n → C w≤1 := by
    intro a ha
    rw [leaf a ha]
    split <;> omega
  have hsum := sum_of_verified n p C hp hl step
  have hz := zero_along n C hsum [] w (by simp [hw]) root
  have hf := leaf w hw
  simp only [List.nil_append] at hz
  cases h : RawParser.verify F (w++[true]) with
  | false => rfl
  | true => simp [h,hz] at hf

#print axioms lift_sum
#print axioms range_of_verified
#print axioms sum_of_verified
#print axioms zero_along
#print axioms verified_rejects_raw
end ATG.PaperII.Range2886
