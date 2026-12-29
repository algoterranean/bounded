import Std
namespace Root2047
theorem first_mask (a b m : Nat) (hm : a ≤ 2*m+b) : 2*m+b ≥ a := hm
theorem delayed_survival (p elig matchCount next err : Nat)
  (he : elig ≤ p) (hm : elig ≤ 2*matchCount+err)
  (hn : next=p-elig+matchCount) : p ≤ 2*next+err := by omega
theorem two_round_survival (all p q e1 e2 : Nat)
  (h1 : all ≤ 2*p+e1) (h2 : p ≤ 2*q+e2) :
  all ≤ 4*q+2*e2+e1 := by omega
theorem repeated (F : Type) (truth verdict : F → Bool)
  (f g : F) (h : f=g) (hgood : truth f=verdict f) :
  truth g=verdict g := by rw [← h]; exact hgood
theorem fallback {F : Type} [DecidableEq F] (first : F) (a b : Bool)
  (key : F) (hne : key≠first) :
  (if key=first then a else b)=b := by simp [hne]
theorem witness_external {W : Type} (Valid : W → Prop)
  (s : Bool) (good : s=true → ∃ w,Valid w) (hs : s=true) :
  ∃ w,Valid w := good hs
theorem rank_exclusion (rounds : Nat) (h : rounds≤2 → False) : 2<rounds := by
  exact Nat.lt_of_not_ge h
#print axioms first_mask
#print axioms delayed_survival
#print axioms two_round_survival
#print axioms repeated
#print axioms fallback
#print axioms witness_external
#print axioms rank_exclusion
end Root2047
