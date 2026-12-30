import Lean
namespace AdviceAndExistence1122

-- Finite bundles of per-scale advice and code.  Constant-factor framing
-- overhead can be accounted for by the same length bound.
def bundleSize : List Nat → Nat
  | [] => 0
  | n::ns => n + bundleSize ns

theorem bundle_bound {ns : List Nat} {m : Nat}
    (h : ∀ n ∈ ns, n ≤ m) : bundleSize ns ≤ ns.length*m := by
  induction ns with
  | nil => simp [bundleSize]
  | cons n ns ih =>
    have hn : n ≤ m := h n (by simp)
    have ht : ∀ q ∈ ns, q ≤ m := fun q hq => h q (by simp [hq])
    have hb := ih ht
    simp [bundleSize, Nat.add_mul, Nat.add_comm] at *
    omega

theorem bundled_scales {ns : List Nat} {m : Nat}
    (hc : ns.length ≤ m) (h : ∀ n ∈ ns, n ≤ m) :
    bundleSize ns ≤ m*m :=
  Nat.le_trans (bundle_bound h) (Nat.mul_le_mul_right _ hc)

theorem code_advice_bundle {codes advices : List Nat} {m : Nat}
    (hc : codes.length ≤ m) (ha : advices.length ≤ m)
    (hcodes : ∀ n ∈ codes, n ≤ m)
    (hadvices : ∀ n ∈ advices, n ≤ m) :
    bundleSize codes + bundleSize advices ≤ 2*(m*m) := by
  have h1 := bundled_scales hc hcodes
  have h2 := bundled_scales ha hadvices
  omega

theorem next_scale_bound {m n j : Nat} (h : m^j ≤ n) :
    m^(j+1) ≤ m*n := by
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left m h

theorem chosen_scale_bound {m n j : Nat}
    (h : j=1 ∨ (1<j ∧ m^(j-1) < n)) :
    m^j ≤ m*(m+n) := by
  cases h with
  | inl hj =>
    subst j
    simp
    calc
      m = m*1 := by simp
      _ ≤ m*(m+n) := by
        by_cases hm : m=0
        · simp [hm]
        · exact Nat.mul_le_mul_left _ (by omega)
  | inr hj =>
    have he : j-1+1=j := by omega
    have hb := next_scale_bound (Nat.le_of_lt hj.2)
    rw [he] at hb
    exact Nat.le_trans hb (Nat.mul_le_mul_left _ (by omega))

-- Advice for larger scale works on all earlier lengths; selecting any scale
-- satisfying n ≤ m^j invokes its own checker, not an instance-specific hint.
variable {F A W : Type}
def PrefixSearch (len : F → Nat) (V : F → W → Prop)
    (g : A → F → W) (a : A) (N : Nat) : Prop :=
  ∀ f b, len f ≤ N → V f b → V f (g a f)

theorem scale_selection {len : F → Nat} {V : F → W → Prop}
    {g : Nat → A → F → W} {ad : Nat → A} {m j : Nat} {f : F} {b : W}
    (h : PrefixSearch len V (g j) (ad j) (m^j))
    (hn : len f ≤ m^j) (hb : V f b) : V f (g j (ad j) f) :=
  h f b hn hb

-- Fixed finite portfolio: search candidates are combined by actual witness checking.
def recover [Inhabited W] (V : F → W → Bool) (gs : List (F → W)) (f : F) : W :=
  match gs with
  | [] => default
  | g::rest => if V f (g f) then g f else recover V rest f

theorem recover_correct [Inhabited W] {V : F → W → Bool} {gs : List (F → W)}
    {f : F} {g : F → W} (hg : g ∈ gs) (hv : V f (g f) = true) :
    V f (recover V gs f) = true := by
  induction gs with
  | nil => simp at hg
  | cons a as ih =>
    by_cases ha : V f (a f) = true
    · simp [recover, ha]
    · have hh : g ∈ as := by
        simp only [List.mem_cons] at hg
        cases hg with
        | inl eq => subst g; exact False.elim (ha hv)
        | inr he => exact he
      simp [recover, ha, ih hh]

theorem finite_portfolio [Inhabited W] {V : F → W → Bool} {gs : List (F → W)}
    (h : ∃ g, g ∈ gs ∧ ∀ f b, V f b = true → V f (g f) = true) :
    ∀ f b, V f b = true → V f (recover V gs f) = true := by
  obtain ⟨g, hg, hc⟩ := h
  intro f b hb
  exact recover_correct hg (hc f b hb)

-- Abstract open invariant for SAT self-reduction.  The invariant is the
-- Boolean output of a supplied correct decider, not an existential assertion.
theorem boolean_prefix_induction (D : Nat → Bool) (N : Nat)
    (hbase : D 0 = true)
    (hstep : ∀ i, i<N → D i=true → D (i+1)=true) :
    ∀ i, i≤N → D i=true := by
  intro i hi
  induction i with
  | zero => exact hbase
  | succ i ih => exact hstep i (by omega) (ih (by omega))

-- If every represented positive input is recovered, SAT is exactly
-- the open witness-verification predicate using the parameterized solver.
theorem perfect_sat_collapse {V : F → W → Prop} {g : F → W}
    (perfect : ∀ f b, V f b → V f (g f)) (f : F) :
    (∃ b, V f b) ↔ V f (g f) := by
  constructor
  · rintro ⟨b,hb⟩
    exact perfect f b hb
  · intro h
    exact ⟨g f,h⟩

-- Cook-Levin certificate transport, instantiated externally for a fixed
-- polynomial-time predicate, followed by the perfect solver.
theorem bounded_exists_collapse {X Y : Type} {V : F → W → Prop}
    {R : X → Y → Prop} {reduce : X → F}
    {enc : X → Y → W} {dec : X → W → Y} {g : F → W}
    (forward : ∀ x y, R x y → V (reduce x) (enc x y))
    (backward : ∀ x w, V (reduce x) w → R x (dec x w))
    (perfect : ∀ f b, V f b → V f (g f)) (x : X) :
    (∃ y, R x y) ↔ V (reduce x) (g (reduce x)) := by
  constructor
  · rintro ⟨y,hy⟩
    exact perfect _ _ (forward _ _ hy)
  · intro h
    exact ⟨dec x (g (reduce x)), backward _ _ h⟩

-- Abstract endpoint-finding argument.  This is the universally true
-- polynomial-time bisection axiom used in a binary PV model.
theorem induction_from_endpoint {P Q : Nat → Prop}
    (equiv : ∀ i, P i ↔ Q i)
    (endpoint : ∀ n, Q 0 → ¬Q n → ∃ i, Q i ∧ ¬ Q (i+1))
    (base : P 0) (step : ∀ i, P i → P (i+1)) :
    ∀ n, P n := by
  classical
  intro n
  by_cases hn : P n
  · exact hn
  · obtain ⟨i,hqi,hni⟩ := endpoint n ((equiv 0).mp base) (fun hnq => hn ((equiv n).mpr hnq))
    exact False.elim (hni ((equiv (i+1)).mp (step i ((equiv i).mpr hqi))))

theorem nat_le_two_pow (m : Nat) : m ≤ 2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    have hp : 0 < 2^m := Nat.pow_pos (by decide)
    omega

-- Compiled wrapper runtime polynomial in native code size plus input size,
-- absorbed by a represented unary degree that depends on code length alone.
theorem wrapper_clock {m n C t : Nat} (hm : 1 ≤ m)
    (ht : t ≤ (m+n)^C) : t ≤ (n+2)^(m*C+C) := by
  have hn : n ≤ m*n := by
    have h := Nat.mul_le_mul_right n hm
    simpa using h
  have hrs : m+n ≤ m*(n+2) := by
    rw [Nat.mul_add]
    omega
  calc
    t ≤ (m+n)^C := ht
    _ ≤ (m*(n+2))^C := Nat.pow_le_pow_left hrs C
    _ = m^C*(n+2)^C := Nat.mul_pow _ _ _
    _ ≤ ((n+2)^m)^C * (n+2)^C := by
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_left (Nat.le_trans (nat_le_two_pow m) (Nat.pow_le_pow_left (by omega) m)) C
    _ = (n+2)^(m*C+C) := by rw [←Nat.pow_mul, ←Nat.pow_add]

-- Pure classical counterexample to a general finite standard-witness
-- extraction principle for ∃c ∀x ∃y, even with dummy y.
def Branch (Q : Nat → Prop) (c x : Nat) : Prop :=
  (c=0 ∧ Q x) ∨ (c>0 ∧ ¬ Q (c-1))

theorem unbounded_existence (Q : Nat → Prop) :
    ∃ c, ∀ x, ∃ _ : Unit, Branch Q c x := by
  classical
  by_cases h : ∀ x, Q x
  · exact ⟨0, fun x => ⟨(), Or.inl ⟨rfl,h x⟩⟩⟩
  · obtain ⟨x,hx⟩ := Classical.not_forall.mp h
    refine ⟨x+1, fun y => ⟨(),Or.inr ⟨by omega,?_⟩⟩⟩
    simpa using hx

theorem zero_witness_iff (Q : Nat → Prop) :
    (∀ x, ∃ _ : Unit, Branch Q 0 x) ↔ ∀ x, Q x := by
  constructor
  · intro h x
    obtain ⟨_,hh⟩ := h x
    cases hh with
    | inl hp => exact hp.2
    | inr hp => omega
  · intro h x
    exact ⟨(),Or.inl ⟨rfl,h x⟩⟩

theorem bounded_witness_equiv (Q : Nat → Prop) (K : Nat)
    (hsmall : ∀ n, n≤K → Q n) :
    (∃ c, c≤K ∧ ∀ x, ∃ _ : Unit, Branch Q c x) ↔ ∀ x, Q x := by
  constructor
  · intro ⟨c,hc,hh⟩ x
    obtain ⟨_,h⟩ := hh x
    cases h with
    | inl hp => exact hp.2
    | inr hp =>
      exact False.elim (hp.2 (hsmall (c-1) (by omega)))
  · intro h
    exact ⟨0,by omega,(zero_witness_iff Q).mpr h⟩

theorem no_bounded_but_unbounded (Q : Nat → Prop) (K : Nat)
    (hsmall : ∀ n, n≤K → Q n) (hfail : ∃ x, ¬Q x) :
    (∃ c, ∀ x, ∃ _ : Unit, Branch Q c x) ∧
    ¬ (∃ c, c≤K ∧ ∀ x, ∃ _ : Unit, Branch Q c x) := by
  refine ⟨unbounded_existence Q,?_⟩
  intro h
  obtain ⟨x,hx⟩ := hfail
  exact hx ((bounded_witness_equiv Q K hsmall).mp h x)

theorem standard_unique_if_true (Q : Nat → Prop) (h : ∀ n, Q n)
    {c : Nat} (hc : ∀ x, ∃ _ : Unit, Branch Q c x) : c=0 := by
  obtain ⟨_,hh⟩ := hc 0
  cases hh with
  | inl hp => exact hp.1
  | inr hp => exact False.elim (hp.2 (h (c-1)))

#print axioms bundle_bound
#print axioms bundled_scales
#print axioms code_advice_bundle
#print axioms next_scale_bound
#print axioms chosen_scale_bound
#print axioms scale_selection
#print axioms recover_correct
#print axioms finite_portfolio
#print axioms boolean_prefix_induction
#print axioms perfect_sat_collapse
#print axioms bounded_exists_collapse
#print axioms induction_from_endpoint
#print axioms nat_le_two_pow
#print axioms wrapper_clock
#print axioms unbounded_existence
#print axioms zero_witness_iff
#print axioms bounded_witness_equiv
#print axioms no_bounded_but_unbounded
#print axioms standard_unique_if_true
end AdviceAndExistence1122
