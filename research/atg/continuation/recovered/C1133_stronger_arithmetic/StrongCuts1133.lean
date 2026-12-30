import Lean
namespace StrongCuts1133

def iter (g : Nat→Nat) : Nat→Nat→Nat
 | 0,n=>n
 | k+1,n=>g (iter g k n)

theorem iter_add (g : Nat→Nat) (i k n : Nat) :
    iter g (i+k) n=iter g k (iter g i n) := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [iter,ih]

theorem iter_mono (g : Nat→Nat) (hg:∀ a b,a≤b→g a≤g b) (k a b : Nat) (h:a≤b) :
    iter g k a≤iter g k b := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact hg _ _ ih
theorem iter_strict (g : Nat→Nat) (hg:∀ a b,a<b→g a<g b) (k a b : Nat) (h:a<b) :
    iter g k a<iter g k b := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact hg _ _ ih

-- If a monotone exponent witness gamma is bounded by d at a scale
-- reached by k+1 iterations from d, then the tower-height slack is k.
-- The converse chooses the base d exactly on the tower grid.
theorem free_to_grid (g gamma : Nat→Nat)
    (hg:∀ a b,a<b→g a<g b) (hh:∀ a b,a≤b→gamma a≤gamma b)
    (base j k d : Nat) (hlo:iter g j base<d) (hhi:d≤iter g (j+1) base)
    (hgood:gamma (iter g (k+1) d)≤d) :
    gamma (iter g (j+1+k) base)≤iter g (j+1) base := by
  have h1:=iter_strict g hg (k+1) _ _ hlo
  rw [←iter_add] at h1
  have he:j+(k+1)=j+1+k:=by omega
  rw [he] at h1
  exact Nat.le_trans (hh _ _ (Nat.le_of_lt h1)) (Nat.le_trans hgood hhi)

theorem grid_to_free (g gamma : Nat→Nat) (base j k : Nat)
    (h:gamma (iter g (j+k) base)≤iter g j base) :
    gamma (iter g k (iter g j base))≤iter g j base := by rwa [←iter_add]

theorem orbit_increasing (g : Nat→Nat) (hg:∀ n,n≤g n) (base i j : Nat) (h:i≤j) :
    iter g i base≤iter g j base := by
  induction j with
  | zero=>
    have h0:i=0:=by omega
    subst i;exact Nat.le_refl _
  | succ j ih =>
    by_cases hi:i=j+1
    · subst i;exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (hg _)

-- Variable-height exponent envelope: any inverse-index deficit of
-- at least k leaves enough room for k successive closure operations.
theorem half_height_slack (g : Nat→Nat) (hg:∀ n,n≤g n)
    (base j k : Nat) (hk:k≤j) :
    iter g ((j+k)/2) base≤iter g j base := by
  apply orbit_increasing g hg
  omega

theorem general_deficit_slack (g : Nat→Nat) (hg:∀ n,n≤g n)
    (base j k deficit : Nat) (h:k≤deficit) :
    iter g (j+k-deficit) base≤iter g j base := by
  apply orbit_increasing g hg
  omega

-- Tower closure handles two-base superexponentiation as well:
-- E_y(x) ≤ E_(x+y)(1) when x≤tower(x), even for nonstandard
-- x,y in the corresponding transfer model.
def E (k x : Nat) := iter (fun n=>2^n) k x
def tower (k : Nat) := E k 1
theorem E_add (i k x : Nat) : E (i+k) x=E k (E i x) := by
  unfold E;exact iter_add _ _ _ _
theorem E_mono (k a b : Nat) (h:a≤b) : E k a≤E k b :=
  iter_mono _ (fun _ _ h=>Nat.pow_le_pow_right (by decide) h) k a b h
theorem exp_gt (x : Nat) : x<2^x := by
  induction x with
  | zero=>decide
  | succ x ih=>rw [Nat.pow_succ];have :=Nat.two_pow_pos x;omega
theorem tower_ge (x : Nat) : x+1≤tower x := by
  induction x with
  | zero=>decide
  | succ x ih=>
    change x+1+1≤2^(tower x)
    have :=exp_gt (tower x)
    omega
theorem tower_strict_step (j : Nat) : tower j<tower (j+1) := exp_gt _
theorem tower_two_base (x y : Nat) : E y x≤tower (x+y) := by
  unfold tower
  rw [E_add]
  apply E_mono
  have h : x+1≤E x 1 := tower_ge x
  omega

-- Exponentiation-closed cut reasoning numerically: enough for products,
-- fixed powers and variable powers, and elementary record dimensions.
theorem variable_clock_bound (n d : Nat) :
    (n+2)^d≤2^((n+2)*d) := by
  have h : n+2≤2^(n+2):=Nat.le_of_lt (exp_gt _)
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left h d
theorem packed_clock_size (d τ : Nat) :
    (d+1)*(τ+1)+1≤(d+τ+2)^2+1 := by
  apply Nat.add_le_add_right
  rw [Nat.pow_succ,Nat.pow_one]
  apply Nat.mul_le_mul <;> omega
theorem packed_trace_size (q b n τ : Nat) :
    (q+2)*b+(τ+1)*(q+2+n+2+15*(τ+1))+1≤
      20*(q+b+n+τ+2)^2+1 := by
  let A:=q+b+n+τ+2
  have h1:(q+2)*b≤A*A:=Nat.mul_le_mul (by dsimp [A];omega) (by dsimp [A];omega)
  have h2:τ+1≤A:=by dsimp [A];omega
  have h3:q+2+n+2+15*(τ+1)≤18*A:=by dsimp [A];omega
  have h4:=Nat.mul_le_mul h2 h3
  have h5:A*(18*A)=18*(A*A):=by ac_rfl
  rw [h5] at h4
  change (q+2)*b+(τ+1)*(q+2+n+2+15*(τ+1))+1≤20*A^2+1
  rw [Nat.pow_succ,Nat.pow_one]
  omega

-- Clock counterexample logic: a proof-certified total counterexample
-- function dominated by g cannot defeat a solver whose exponent fits
-- the slow inverse of g. This is a finite arithmetic implication,
-- not a formalization of the witnessing theorem or of PA/ZFC.
theorem slow_exponent_blocks_failure
    (t h g : Nat→Nat) (d n : Nat)
    (ht:t n≤(n+2)^(h n))
    (hdom:n<g d)
    (hinv:∀ n d,n<g d→h n≤d) :
    t n≤(n+2)^d := Nat.le_trans ht (Nat.pow_le_pow_right (by omega) (hinv n d hdom))

theorem counterexample_race {X : Type} (trueAx failure : X→Prop)
    (hall:∀ x,trueAx x) (h:∃ x,¬trueAx x∨failure x) :
    ∃ x,failure x := by
  obtain ⟨x,hx⟩:=h
  rcases hx with hn|hf
  · exact False.elim (hn (hall x))
  · exact ⟨x,hf⟩

-- Bounded truth of all local checkers permits a first-terminal
-- chronological witness by least-index search, represented here by
-- its elementary minimality property.
theorem first_terminal_positive (live : Nat→Prop) (τ : Nat)
    (h0:live 0) (ht:¬live τ) (hfirst:∀ i<τ,live i) :
    0<τ ∧ ∀ i<τ,live i := by
  refine ⟨?_,hfirst⟩
  by_cases h:τ=0
  · subst τ;exact False.elim (ht h0)
  · omega

#print axioms iter_add
#print axioms iter_mono
#print axioms iter_strict
#print axioms free_to_grid
#print axioms grid_to_free
#print axioms orbit_increasing
#print axioms half_height_slack
#print axioms general_deficit_slack
#print axioms E_add
#print axioms E_mono
#print axioms exp_gt
#print axioms tower_ge
#print axioms tower_strict_step
#print axioms tower_two_base
#print axioms variable_clock_bound
#print axioms packed_clock_size
#print axioms packed_trace_size
#print axioms slow_exponent_blocks_failure
#print axioms counterexample_race
#print axioms first_terminal_positive
end StrongCuts1133
