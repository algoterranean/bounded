import Std

namespace ATG.CompletionMultiplicity

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

/-- Removing p factors of a factorial costs at most n^p. -/
theorem factorial_tail_bound (p n : Nat) (hp : p ≤ n) :
    fact n ≤ n^p * fact (n-p) := by
  induction p generalizing n with
  | zero => simp
  | succ p ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn : p ≤ n := by omega
      have h := ih n hn
      have hpow := Nat.pow_le_pow_left (Nat.le_succ n) p
      have h' : fact n ≤ (n+1)^p * fact (n-p) :=
        Nat.le_trans h (Nat.mul_le_mul_right _ hpow)
      rw [fact, Nat.pow_succ]
      have hsub : n+1-(p+1) = n-p := by omega
      rw [hsub]
      calc
        (n+1)*fact n ≤ (n+1)*((n+1)^p*fact (n-p)) :=
          Nat.mul_le_mul_left _ h'
        _ = (n+1)^p*(n+1)*fact (n-p) := by ac_rfl

/-- Natural-number telescoping bound (division-free Bernoulli estimate).
The extra factor x=y+p avoids predecessor or rational powers. -/
theorem telescope_power (y p : Nat) :
    ∀ n, (y+p)^n*(y+p) ≤ y^n*(y+p) + n*p*(y+p)^n := by
  intro n
  let x := y+p
  change x^n*x ≤ y^n*x+n*p*x^n
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : y^n ≤ x^n :=
      Nat.pow_le_pow_left (by dsimp [x]; omega) n
    have ha := Nat.mul_le_mul_right p hpow
    -- Expand x^n*x^(2) using the inductive bound on BOTH terms:
    -- x^(n+1)*x ≤ (y^n*x+n*p*x^n)*x.
    have hn' := Nat.mul_le_mul_right x ih
    -- The following algebra uses x=y+p and replaces y^n*p by x^n*p.
    have hy : y^n*x*x ≤ y^(n+1)*x+p*x^(n+1) := by
      calc
        y^n*x*x = (y^n*y + y^n*p)*x := by
          rw [← Nat.mul_add]
        _ ≤ (y^n*y+x^n*p)*x := Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_refl _) ha)
        _ = y^(n+1)*x+p*x^(n+1) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.add_mul]; ac_rfl
    calc
      x^(n+1)*x = x^n*x*x := by rw [Nat.pow_succ]
      _ ≤ (y^n*x+n*p*x^n)*x := hn'
      _ = y^n*x*x + n*p*x^(n+1) := by rw [Nat.add_mul, Nat.pow_succ]; ac_rfl
      _ ≤ y^(n+1)*x + p*x^(n+1) + n*p*x^(n+1) :=
        Nat.add_le_add_right hy _
      _ = y^(n+1)*x+(n+1)*p*x^(n+1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
        omega

/-- Under 2*p*n ≤ l, (l-p)^n is at least half of l^n.
Only integer multiplication inequalities are used. -/
theorem half_power (l p n : Nat) (hl : 0 < l) (hp : p ≤ l)
    (small : 2*p*n ≤ l) : l^n ≤ 2*(l-p)^n := by
  have heq : l-p+p = l := Nat.sub_add_cancel hp
  have ht := telescope_power (l-p) p n
  rw [heq] at ht
  have hs := Nat.mul_le_mul_right (l^n) small
  have hscaled := Nat.mul_le_mul_left 2 ht
  rw [Nat.mul_add] at hscaled
  have hc : 2*(n*p*l^n) = (2*p*n)*l^n := by ac_rfl
  rw [hc] at hscaled
  have hk : l^n*l ≤ 2*((l-p)^n*l) := by
    have h1 : 2*(l^n*l) ≤ 2*((l-p)^n*l) + l^n*l := by
      calc
        _ ≤ 2*((l-p)^n*l)+(2*p*n)*l^n := hscaled
        _ ≤ 2*((l-p)^n*l)+l^n*l := by
          rw [Nat.mul_comm (l^n) l]
          exact Nat.add_le_add_left hs _
    omega
  apply Nat.le_of_mul_le_mul_right _ hl
  rw [Nat.mul_assoc]
  exact hk

/-- Integer lower bound for the E316 completion count, given its elementary
extension-product formula. u is the number of already specified path edges.
Under 2*p*p*k ≤ l, at least 1/(2*l^u) of all completions are counted. -/
theorem completion_fraction (l p k u : Nat) (hl : 0 < l)
    (hp : p ≤ l) (hu : u ≤ p*k) (small : 2*p*(p*k) ≤ l) :
    (fact l)^k ≤ 2*l^u*((l-p)^(p*k-u)*(fact (l-p))^k) := by
  have hf := Nat.pow_le_pow_left (factorial_tail_bound p l hp) k
  rw [Nat.mul_pow, ← Nat.pow_mul] at hf
  have hh := half_power l p (p*k) hl hp small
  have hs : (l-p)^(p*k) ≤ l^u*(l-p)^(p*k-u) := by
    have heq : p*k = u+(p*k-u) := by omega
    calc
      (l-p)^(p*k) = (l-p)^(u+(p*k-u)) := congrArg (fun a => (l-p)^a) heq
      _ = (l-p)^u*(l-p)^(p*k-u) := Nat.pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le l p) u)
  calc
    _ ≤ l^(p*k)*(fact (l-p))^k := hf
    _ ≤ (2*(l-p)^(p*k))*(fact (l-p))^k := Nat.mul_le_mul_right _ hh
    _ ≤ (2*(l^u*(l-p)^(p*k-u)))*(fact (l-p))^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by ac_rfl

theorem fact_positive : ∀ n, 0 < fact n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fact]
    exact Nat.mul_pos (Nat.zero_lt_succ n) ih

/-- Combine the completion-product estimate with decoded incidence counting.
B bad restrictions, R total restrictions, G full graphs, U advice slots,
C total restrictions per graph. The second premise is full incidence
regularity. The conclusion is a cross-multiplied probability bound B/R. -/
theorem bad_fraction (l p k u B R G U C : Nat)
    (hl : 0 < l) (hp : p ≤ l) (hu : u ≤ p*k)
    (small : 2*p*(p*k) ≤ l)
    (badCount : B*((l-p)^(p*k-u)*(fact (l-p))^k) ≤ G*U)
    (allCount : G*C = R*(fact l)^k) :
    B*C ≤ 2*l^u*R*U := by
  let F := (fact l)^k
  let L := (l-p)^(p*k-u)*(fact (l-p))^k
  let A := 2*l^u
  have hf : F ≤ A*L := completion_fraction l p k u hl hp hu small
  have hpos : 0 < F := Nat.pow_pos (fact_positive l)
  have badCount' : B*L ≤ G*U := badCount
  have allCount' : G*C = R*F := allCount
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    B*C*F ≤ B*C*(A*L) := Nat.mul_le_mul_left _ hf
    _ = A*(B*L)*C := by ac_rfl
    _ ≤ A*(G*U)*C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ badCount')
    _ = A*(G*C)*U := by ac_rfl
    _ = A*(R*F)*U := by rw [allCount']
    _ = A*R*U*F := by ac_rfl

/-- Sum a uniform scaled lower bound across nonuniform incidence counts. -/
theorem scaled_sum (counts : List Nat) (F A : Nat)
    (pointwise : ∀ e, e ∈ counts → F ≤ A*e) :
    counts.length*F ≤ A*counts.sum := by
  induction counts with
  | nil => simp
  | cons e rest ih =>
    have h := pointwise e (by simp)
    have hr := ih (fun a ha => pointwise a (List.mem_cons_of_mem _ ha))
    rw [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

/-- Nonuniform extension counts across bad restrictions. Each bad
restriction can have its own number p of disjoint partial paths and
its own u edges. cap bounds u uniformly; counts enumerates actual
encoding multiplicities, not merely their lower-bound expressions. -/
theorem bad_fraction_variable (l k cap R G U C : Nat) (counts : List Nat)
    (hl : 0 < l)
    (localEstimate : ∀ e, e ∈ counts → ∃ p u,
      p ≤ l ∧ u ≤ p*k ∧ u ≤ cap ∧ 2*p*(p*k) ≤ l ∧
      (l-p)^(p*k-u)*(fact (l-p))^k ≤ e)
    (badCount : counts.sum ≤ G*U)
    (allCount : G*C = R*(fact l)^k) :
    counts.length*C ≤ 2*l^cap*R*U := by
  let F := (fact l)^k
  let A := 2*l^cap
  have hpt : ∀ e, e ∈ counts → F ≤ A*e := by
    intro e he
    obtain ⟨p, u, hp, hu, hcap, hs, hlow⟩ := localEstimate e he
    have hfrac := completion_fraction l p k u hl hp hu hs
    have hpw := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hl hcap)
    exact Nat.le_trans hfrac (Nat.mul_le_mul hpw hlow)
  have hsum := scaled_sum counts F A hpt
  have hpos : 0 < F := Nat.pow_pos (fact_positive l)
  have allCount' : G*C = R*F := allCount
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    counts.length*C*F = counts.length*F*C := by ac_rfl
    _ ≤ A*counts.sum*C := Nat.mul_le_mul_right _ hsum
    _ ≤ A*(G*U)*C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ badCount)
    _ = A*(G*C)*U := by ac_rfl
    _ = A*(R*F)*U := by rw [allCount']
    _ = A*R*U*F := by ac_rfl

end ATG.CompletionMultiplicity
#print axioms ATG.CompletionMultiplicity.bad_fraction_variable
#print axioms ATG.CompletionMultiplicity.bad_fraction
#print axioms ATG.CompletionMultiplicity.completion_fraction
