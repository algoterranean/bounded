import Std

namespace Z2299

-- Abstract finite challenge source: history h is an infinite continuation;
-- actual query terms use only preceding entries (the lemma needs no stronger assumption).
def Winning {X Y : Type} (Q : X → Y → Prop) (k : Nat)
    (W : Nat → (Nat → Y) → X) : Prop :=
  ∀ h, ∃ i, i < k ∧ ¬ Q (W i h) (h i)

def pad {X Y : Type} (m : Nat) (P W : Nat → (Nat → Y) → X)
    (i : Nat) (h : Nat → Y) : X :=
  if i < m then P i h else W (i-m) (fun j => h (j+m))

theorem winning_pad {X Y : Type} (Q : X → Y → Prop)
    (k m : Nat) (P W : Nat → (Nat → Y) → X)
    (hw : Winning Q k W) : Winning Q (m+k) (pad m P W) := by
  intro h
  obtain ⟨i, hi, hf⟩ := hw (fun j => h (j+m))
  refine ⟨i+m, by omega, ?_⟩
  have hm : ¬ i+m < m := by omega
  simpa [pad,hm] using hf

-- Pairwise unit conjunction: each side writes its own literal value.
theorem paired_units {n : Nat} (a b w : Fin n → Bool)
    (h : ∀ i, w i = a i ∧ w i = b i) : a = b := by
  funext i
  exact (h i).1.symm.trans (h i).2

theorem paired_units_exists {n : Nat} (a b : Fin n → Bool) :
    (∃ w : Fin n → Bool, ∀ i, w i = a i ∧ w i = b i) ↔ a = b := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h
    exact paired_units a b w hw
  · intro h
    subst b
    exact ⟨a,fun _ => ⟨rfl,rfl⟩⟩

-- A two-copy exact dyadic phase (the scaling is integral, never divided mod 4).
def diag (a b : Nat) : Nat := if a=b then 2 else 0

theorem half_identity_two_copy (a b c d : Nat) :
    (diag a b * diag c d) % 8 = (if a=b ∧ c=d then 4 else 0) := by
  unfold diag
  split <;> split <;> simp_all

-- List evaluation for causal sources, in chronological order.
def Pass {X Y : Type} (W : List Y → X) (Q : X → Y → Prop)
    (p : List Y) : List Y → Prop
  | [] => True
  | y::ys => Q (W p) y ∧ Pass W Q (p ++ [y]) ys

def NPass {X Y : Type} (W : List Y → X) (Q : X → Y → Prop)
    (norm : X → Y → Y) (p : List Y) : List Y → Prop
  | [] => True
  | y::ys => Q (W p) y ∧ NPass W Q norm (p ++ [norm (W p) y]) ys

theorem normalized_run_lifts {X Y : Type} (W : List Y → X)
    (Q : X → Y → Prop) (norm : X → Y → Y)
    (safe : ∀ x y, Q x y → Q x (norm x y))
    (p ys : List Y) (h : NPass W Q norm p ys) :
    ∃ zs : List Y, zs.length = ys.length ∧ Pass W Q p zs := by
  induction ys generalizing p with
  | nil => exact ⟨[], rfl, trivial⟩
  | cons y ys ih =>
    have h0 : Q (W p) y := h.1
    have h1 : NPass W Q norm (p ++ [norm (W p) y]) ys := h.2
    obtain ⟨zs,hz,hp⟩ := ih (p ++ [norm (W p) y]) h1
    refine ⟨norm (W p) y :: zs, by simp [hz], ?_⟩
    exact ⟨safe (W p) y h0,hp⟩

theorem winning_preserved_normalization {X Y : Type} (W : List Y → X)
    (Q : X → Y → Prop) (norm : X → Y → Y)
    (safe : ∀ x y, Q x y → Q x (norm x y))
    (k : Nat)
    (win : ∀ zs : List Y, zs.length=k → ¬ Pass W Q [] zs)
    (ys : List Y) (hy : ys.length=k) : ¬ NPass W Q norm [] ys := by
  intro h
  obtain ⟨zs,hz,hp⟩ := normalized_run_lifts W Q norm safe [] ys h
  exact win zs (hz.trans hy) hp

-- A schematic factorization of the historical YES check: physical data and
-- validated assignment are separate; replacing an assignment never changes P.
theorem replace_yes {R A : Type} (Physical : R → Prop) (Val : A → Prop)
    (r : R) (old new : A) (h : Physical r ∧ Val old) (hn : Val new) :
    Physical r ∧ Val new := ⟨h.1,hn⟩

theorem chosen_witness_fixes {A : Type} (w x y : A) :
    (fun _ : A => w) x = (fun _ : A => w) y := rfl

theorem lower_block_exp (s i j : Nat) (hj : j < s) (h : j < i) :
    s ≤ i + (s-1-j) := by omega

theorem diagonal_block_exp (s i : Nat) (hi : i < s) :
    i + (s-1-i) = s-1 := by omega

theorem power_zero_at_precision (p s t : Nat) (h : s ≤ t) :
    p^t % p^s = 0 := by
  obtain ⟨k,hk⟩ : ∃ k, t = s+k := ⟨t-s,by omega⟩
  rw [hk,Nat.pow_add]
  exact Nat.mul_mod_right _ _

#print axioms lower_block_exp
#print axioms diagonal_block_exp
#print axioms power_zero_at_precision
#print axioms replace_yes
#print axioms chosen_witness_fixes
#print axioms winning_pad
#print axioms paired_units
#print axioms paired_units_exists
#print axioms half_identity_two_copy
#print axioms normalized_run_lifts
#print axioms winning_preserved_normalization

end Z2299
