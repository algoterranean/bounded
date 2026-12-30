import Lean
namespace IteratedGrowth1118

variable {F W R : Type}
def Original (Term Yes No : F → R → Prop) (V : F → W → Prop) (f : F) : Prop :=
  ∃ r, Term f r ∧ ((Yes f r ∧ ∃ a, V f a) ∨ (No f r ∧ ∀ b, ¬V f b))

def Challenge (Term Yes No : F → R → Prop) (V : F → W → Prop) (f : F) : Prop :=
  ∀ b, ∃ r a, Term f r ∧ ((Yes f r ∧ V f a) ∨ (No f r ∧ ¬V f b))

theorem original_to_challenge [Inhabited W]
    {Term Yes No : F → R → Prop} {V : F → W → Prop} {f : F} :
    Original Term Yes No V f → Challenge Term Yes No V f := by
  intro ⟨r, ht, h⟩ b
  cases h with
  | inl p =>
    obtain ⟨a, ha⟩ := p.2
    exact ⟨r, a, ht, Or.inl ⟨p.1, ha⟩⟩
  | inr p => exact ⟨r, default, ht, Or.inr ⟨p.1, p.2 b⟩⟩

theorem challenge_to_original [Inhabited W]
    {Term Yes No : F → R → Prop} {V : F → W → Prop} {f : F}
    (unique : ∀ r r', Term f r → Term f r' → No f r → ¬Yes f r') :
    Challenge Term Yes No V f → Original Term Yes No V f := by
  intro h
  obtain ⟨r,a,ht,hh⟩ := h default
  cases hh with
  | inl p => exact ⟨r,ht,Or.inl ⟨p.1,a,p.2⟩⟩
  | inr p =>
    refine ⟨r, ht, Or.inr ⟨p.1, ?_⟩⟩
    intro b hb
    obtain ⟨r',a',ht',q⟩ := h b
    cases q with
    | inl y => exact unique r r' ht ht' p.1 y.1
    | inr n => exact n.2 hb

theorem challenge_to_original_classical [Inhabited W]
    {Term Yes No : F → R → Prop} {V : F → W → Prop} {f : F} :
    Challenge Term Yes No V f → Original Term Yes No V f := by
  classical
  intro h
  by_cases hs : ∃ b, V f b
  · obtain ⟨b,hb⟩ := hs
    obtain ⟨r,a,ht,hr⟩ := h b
    cases hr with
    | inl y => exact ⟨r,ht,Or.inl ⟨y.1,a,y.2⟩⟩
    | inr n => exact False.elim (n.2 hb)
  · obtain ⟨r,a,ht,hr⟩ := h default
    cases hr with
    | inl y => exact False.elim (hs ⟨a,y.2⟩)
    | inr n => exact ⟨r,ht,Or.inr ⟨n.1,fun b hb => hs ⟨b,hb⟩⟩⟩

theorem exact_normal_form [Inhabited W]
    {Term Yes No : F → R → Prop} {V : F → W → Prop} {f : F} :
    Original Term Yes No V f ↔ Challenge Term Yes No V f :=
  ⟨original_to_challenge, challenge_to_original_classical⟩

def level (H : Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => m
  | k+1 => H (level H m k)

theorem step_domination {H : Nat → Nat} {m : Nat}
    (h : ∀ n, n ≤ H n) (k : Nat) :
    level H m k ≤ level H m (k+1) := h _

theorem cut_downward {H : Nat → Nat} {m x y : Nat}
    (h : ∃ k, x ≤ level H m k) (hle : y ≤ x) :
    ∃ k, y ≤ level H m k := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,Nat.le_trans hle hk⟩

theorem cut_closed_H {H : Nat → Nat} {m x : Nat}
    (mono : ∀ a b, a ≤ b → H a ≤ H b)
    (h : ∃ k, x ≤ level H m k) :
    ∃ k, H x ≤ level H m k := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1,mono x _ hk⟩

theorem cut_closed_square {H : Nat → Nat} {m x : Nat}
    (hH : ∀ n, n*n ≤ H n) (h : ∃ k, x ≤ level H m k) :
    ∃ k, x*x ≤ level H m k := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+1, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul hk hk) (hH _)

theorem clock_from_coarse {n d t : Nat} (h : t ≤ 2^d) :
    t ≤ (n+2)^d := by
  exact Nat.le_trans h (Nat.pow_le_pow_left (by omega) d)

theorem sufficient_stress {H T : Nat → Nat} {m n : Nat}
    (mono : ∀ a b, a ≤ b → T a ≤ T b)
    (hcut : ∃ k, n ≤ level H m k)
    (upper : ∀ k, T (level H m k) ≤ 2^m) :
    T n ≤ (n+2)^m := by
  obtain ⟨k,hk⟩ := hcut
  exact clock_from_coarse (Nat.le_trans (mono n _ hk) (upper k))

theorem reply_strategy_impossible {I : Type} (Good : I → Prop)
    (allGood : ∀ i, Good i) (claimsFailure : ∃ i, ¬Good i) : False := by
  obtain ⟨i,hi⟩ := claimsFailure
  exact hi (allGood i)

theorem finite_prefix_iteration {H T : Nat → Nat} {m : Nat}
    (h : ∀ n, T n ≤ H n) (k : Nat) :
    T (level H m k) ≤ level H m (k+1) :=
  h _

#print axioms original_to_challenge
#print axioms challenge_to_original
#print axioms challenge_to_original_classical
#print axioms exact_normal_form
#print axioms step_domination
#print axioms cut_downward
#print axioms cut_closed_H
#print axioms cut_closed_square
#print axioms clock_from_coarse
#print axioms sufficient_stress
#print axioms reply_strategy_impossible
#print axioms finite_prefix_iteration
end IteratedGrowth1118
