import Std
namespace SingleUniversalPCM

def CountBound (P : Nat → Prop) (B : Nat) : Prop :=
  ∀ l : List Nat, l.Nodup → (∀ n, n ∈ l → P n) → l.length ≤ B

def Infinite (P : Nat → Prop) : Prop :=
  ∀ k : Nat, ∃ n, k ≤ n ∧ P n

theorem map_nodup {f : Nat → Nat} (inj : ∀ x y, f x = f y → x = y)
    (l : List Nat) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨x,hx,heq⟩ := List.mem_map.mp hm
      exact h'.1 (by simpa [inj x a heq] using hx)
    · exact ih h'.2

theorem countBound_pullback (f : Nat → Nat) (inj : ∀ x y, f x = f y → x = y)
    (P Q : Nat → Prop) (B : Nat) (h : ∀ n, P n → Q (f n))
    (hb : CountBound Q B) : CountBound P B := by
  intro l nd hall
  have hm : ∀ m, m ∈ l.map f → Q m := by
    intro m hm
    obtain ⟨n,hn,heq⟩ := List.mem_map.mp hm
    rw [←heq]
    exact h n (hall n hn)
  simpa using hb (l.map f) (map_nodup inj l nd) hm

theorem partial_modulus_pullback (f tau : Nat → Nat)
    (inj : ∀ x y, f x = f y → x = y)
    (R Q : Nat → Nat → Prop) (S' : Nat → Prop)
    (b : Nat → Option Nat)
    (transport : ∀ j n, R j n → Q (tau j) (f n))
    (hbound : ∀ j, (∃ m, S' m ∧ Q j m) →
       ∃ B, b j = some B ∧ CountBound (fun m => S' m ∧ Q j m) B) :
    ∀ j, (∃ n, S' (f n) ∧ R j n) →
      ∃ B, b (tau j) = some B ∧ CountBound (fun n => S' (f n) ∧ R j n) B := by
  intro j hn
  obtain ⟨n,hs,hr⟩ := hn
  obtain ⟨B,hb,hcount⟩ := hbound (tau j) ⟨f n,hs,transport j n hr⟩
  exact ⟨B,hb,countBound_pullback f inj _ _ B (fun m hm=>⟨hm.1,transport j m hm.2⟩) hcount⟩

theorem infinite_image (f : Nat → Nat) (growth : ∀ n, n ≤ f n)
    (P : Nat → Prop) (h : Infinite P) :
    Infinite (fun m => ∃ n, P n ∧ f n = m) := by
  intro k
  obtain ⟨n,hk,hn⟩ := h k
  exact ⟨f n, Nat.le_trans hk (growth n),n,hn,rfl⟩

theorem infinite_image_pullback (f : Nat → Nat)
    (strict : ∀ n m, n < m → f n < f m)
    (P : Nat → Prop) (h : Infinite (fun m => ∃ n, P n ∧ f n = m)) :
    Infinite P := by
  intro k
  obtain ⟨m,hm,n,hn,heq⟩ := h (f k)
  refine ⟨n,?_,hn⟩
  by_cases hkn : k ≤ n
  · exact hkn
  · have hnk : n < k := by omega
    have hlt := strict n k hnk
    rw [heq] at hlt
    omega
  
#print axioms map_nodup
#print axioms countBound_pullback
#print axioms partial_modulus_pullback
#print axioms infinite_image
#print axioms infinite_image_pullback
end SingleUniversalPCM
