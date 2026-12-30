import Std
namespace Root2367

theorem lossRetention (good loss target : Nat)
    (hg : target ≤ good) (hl : 2*loss ≤ target) :
    target ≤ 2*(good-loss) := by omega

theorem finiteTwoLoss (good l1 l2 target : Nat)
    (hg : target ≤ good) (hl : 2*(l1+l2) ≤ target) :
    target ≤ 2*(good-(l1+l2)) := by omega

theorem nestedMem {A : Type} (S : Nat → A → Prop)
    (step : ∀ i x, S (i+1) x → S i x) (x : A) :
    ∀ k i, i≤k → S k x → S i x := by
  intro k
  induction k with
  | zero =>
    intro i hi hs
    have he : i=0 := by omega
    simpa [he] using hs
  | succ k ih =>
    intro i hi hs
    by_cases he : i=k+1
    · simpa [he] using hs
    · have h : i≤k := by omega
      exact ih i h (step k x hs)

theorem hitCofinal {A : Type} (heavy : Nat → Prop)
    (test : Nat → A → Prop) (cofinal : ∀ N, ∃ n, N≤n ∧ heavy n)
    (hit : ∀ n, heavy n → ∃ a, test n a) :
    ∀ N, ∃ n a, N≤n ∧ test n a := by
  intro N
  obtain ⟨n,hn,hd⟩ := cofinal N
  obtain ⟨a,ha⟩ := hit n hd
  exact ⟨n,a,hn,ha⟩

theorem listSelectedSound {A : Type} (L : List A) (p : A → Bool)
    (a : A) (h : L.find? p = some a) : p a = true := by
  exact List.find?_some h

theorem listHitSound {A : Type} (L : List A) (p : A → Bool)
    (h : L.any p = true) : ∃ a, a ∈ L ∧ p a = true := by
  simpa only [List.any_eq_true] using h

theorem supportGap (support cube : Nat) (h : 8*support≤cube) :
    7*support ≤ cube-support := by omega

#print axioms lossRetention
#print axioms finiteTwoLoss
#print axioms nestedMem
#print axioms hitCofinal
#print axioms listSelectedSound
#print axioms listHitSound
#print axioms supportGap
end Root2367
