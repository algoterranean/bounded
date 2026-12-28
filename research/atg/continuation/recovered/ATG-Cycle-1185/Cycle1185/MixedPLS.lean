import Std
set_option autoImplicit false
namespace Cycle1185
variable {X : Type}

structure S (X : Type) where
  lo : Nat
  hi : Nat
  w : X

def filtered (cost : X → Nat) (raw : Nat → Option X) (b : Nat) : Option X :=
  match raw b with
  | none => none
  | some w => if cost w ≤ b then some w else none

theorem filtered_cost (cost : X → Nat) (raw : Nat → Option X)
    (b : Nat) (w : X) (h : filtered cost raw b = some w) : cost w ≤ b := by
  unfold filtered at h
  split at h
  · contradiction
  · rename_i v hv
    split at h
    · rename_i hc
      cases h
      exact hc
    · contradiction

def good (cost : X → Nat) (ask : Nat → Option X) (p : S X) : Prop :=
  p.lo < p.hi ∧ cost p.w ≤ p.hi ∧ (p.lo = 0 ∨ ask p.lo = none)

def next (ask : Nat → Option X) (p : S X) : S X :=
  if p.lo+1 < p.hi then
    let b := (p.lo+p.hi)/2
    match ask b with
    | none => ⟨b,p.hi,p.w⟩
    | some w => ⟨p.lo,b,w⟩
  else p

theorem next_good (cost : X → Nat) (ask : Nat → Option X)
    (valid : ∀ b w, ask b = some w → cost w ≤ b) (p : S X)
    (hg : good cost ask p) : good cost ask (next ask p) := by
  rcases hg with ⟨hlt,hw,hn⟩
  unfold next
  split
  · rename_i h
    have hmid : p.lo < (p.lo+p.hi)/2 ∧ (p.lo+p.hi)/2 < p.hi := by omega
    dsimp only
    split
    · rename_i he
      exact ⟨hmid.2,hw,Or.inr he⟩
    · rename_i w he
      exact ⟨hmid.1,valid _ _ he,hn⟩
  · exact ⟨hlt,hw,hn⟩

def deficit (p : S X) : Nat := p.hi-p.lo-1

theorem halving (cost : X → Nat) (ask : Nat → Option X)
    (p : S X) (hg : good cost ask p) :
    2 * deficit (next ask p) ≤ deficit p := by
  rcases hg with ⟨hlt,hw,hn⟩
  unfold next
  split
  · rename_i h
    dsimp only
    split <;> simp [deficit] <;> omega
  · simp [deficit]
    omega

def it (ask : Nat → Option X) (p : S X) : Nat → S X
  | 0 => p
  | n+1 => next ask (it ask p n)

theorem it_good (cost : X → Nat) (ask : Nat → Option X)
    (valid : ∀ b w, ask b = some w → cost w ≤ b)
    (p : S X) (hg : good cost ask p) (n : Nat) :
    good cost ask (it ask p n) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact next_good cost ask valid _ ih

theorem it_halving (cost : X → Nat) (ask : Nat → Option X)
    (valid : ∀ b w, ask b = some w → cost w ≤ b)
    (p : S X) (hg : good cost ask p) (n : Nat) :
    2^n * deficit (it ask p n) ≤ deficit p := by
  induction n with
  | zero => simp [it]
  | succ n ih =>
    have hh := halving cost ask (it ask p n) (it_good cost ask valid p hg n)
    calc
      2^(n+1) * deficit (it ask p (n+1)) =
        2^n * (2 * deficit (next ask (it ask p n))) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
        rfl
      _ ≤ 2^n * deficit (it ask p n) := Nat.mul_le_mul_left _ hh
      _ ≤ deficit p := ih

theorem adjacent_after (cost : X → Nat) (ask : Nat → Option X)
    (valid : ∀ b w, ask b = some w → cost w ≤ b)
    (p : S X) (hg : good cost ask p) (n : Nat) (hb : deficit p < 2^n) :
    (it ask p n).hi = (it ask p n).lo+1 := by
  have hh := it_halving cost ask valid p hg n
  have hgood := (it_good cost ask valid p hg n).1
  have hz : deficit (it ask p n) = 0 := by
    by_cases hc : deficit (it ask p n) = 0
    · exact hc
    · have hc1 : 1 ≤ deficit (it ask p n) := by omega
      have hm : 2^n ≤ 2^n * deficit (it ask p n) := by
        simpa using Nat.mul_le_mul_left (2^n) hc1
      omega
  unfold deficit at hz
  omega

theorem mixed_result (cost : X → Nat) (ask : Nat → Option X)
    (succ : X → X) (positive : ∀ w, 0 < cost w)
    (p : S X) (hg : good cost ask p) (ha : p.hi=p.lo+1) :
    cost p.w ≤ cost (succ p.w) ∨
    (ask p.lo = none ∧ cost (succ p.w) ≤ p.lo) := by
  rcases hg with ⟨hlt,hw,hn⟩
  by_cases h : cost p.w ≤ cost (succ p.w)
  · exact Or.inl h
  · right
    have hc := positive (succ p.w)
    have hb : cost (succ p.w) ≤ p.lo := by omega
    refine ⟨?_,hb⟩
    rcases hn with hzero | he
    · omega
    · exact he

theorem run_mixed (cost : X → Nat) (raw : Nat → Option X)
    (succ : X → X) (w0 : X) (positive : ∀ w, 0 < cost w)
    (n : Nat) (hb : cost w0-1 < 2^n) :
    let ask := filtered cost raw
    let p := it ask ⟨0,cost w0,w0⟩ n
    cost p.w ≤ cost (succ p.w) ∨
      (ask p.lo = none ∧ cost (succ p.w) ≤ p.lo) := by
  dsimp only
  have hg : good cost (filtered cost raw) ⟨0,cost w0,w0⟩ :=
    ⟨positive w0,Nat.le_refl _,Or.inl rfl⟩
  have hv := filtered_cost cost raw
  exact mixed_result cost _ succ positive _ (it_good cost _ hv _ hg n)
    (adjacent_after cost _ hv _ hg n hb)

theorem disjunction_exchange {E Z A B : Type} [Nonempty Z] [Nonempty B]
    (Bad : E → Z → Prop) (Sol : A → B → Prop) :
    ((∀ e, ∃ z, Bad e z) ∨ (∀ a, ∃ b, Sol a b)) ↔
      (∀ e a, ∃ z b, Bad e z ∨ Sol a b) := by
  classical
  constructor
  · intro h e a
    rcases h with hl | hr
    · obtain ⟨z,hz⟩ := hl e
      exact ⟨z,Classical.choice inferInstance,Or.inl hz⟩
    · obtain ⟨b,hb⟩ := hr a
      exact ⟨Classical.choice inferInstance,b,Or.inr hb⟩
  · intro h
    by_cases hl : ∀ e, ∃ z, Bad e z
    · exact Or.inl hl
    · right
      have he : ∃ e, ∀ z, ¬ Bad e z := by
        by_cases he' : ∃ e, ∀ z, ¬ Bad e z
        · exact he'
        · apply False.elim
          apply hl
          intro e
          by_cases hz : ∃ z, Bad e z
          · exact hz
          · apply False.elim
            apply he'
            exact ⟨e,fun z hb => hz ⟨z,hb⟩⟩
      obtain ⟨e,he⟩ := he
      intro a
      obtain ⟨z,b,hz⟩ := h e a
      exact ⟨b,hz.resolve_left (he z)⟩

#print axioms disjunction_exchange
#print axioms filtered_cost
#print axioms next_good
#print axioms halving
#print axioms it_good
#print axioms it_halving
#print axioms adjacent_after
#print axioms mixed_result
#print axioms run_mixed
end Cycle1185
