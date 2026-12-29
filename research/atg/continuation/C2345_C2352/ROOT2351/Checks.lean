import Std
namespace Root2351

theorem fairBet (v : Nat) : 3*v+v=4*v := by omega

theorem tagInjective {I X : Type} (tag : X → I) (x y : X)
    (a b : I) (ha : tag x=a) (hb : tag y=b) (h : a≠b) : x≠y := by
  intro e
  apply h
  rw [←ha,←hb,e]

theorem anyAdviceHit {A W X : Type} (f : A → W) (good : W → Prop)
    (project : W → X) (goodX : X → Prop)
    (sound : ∀ w, good w → goodX (project w))
    (hit : ∃ a, good (f a)) : ∃ x, goodX x := by
  obtain ⟨a,h⟩ := hit
  exact ⟨project (f a),sound (f a) h⟩

theorem accountBound (e C bets : Nat) (h : e+C≥bets) :
    bets≤e+C := h

theorem addExceptions (late early bound cutoff : Nat)
    (h1 : late≤bound) (h2 : early≤cutoff) :
    late+early≤bound+cutoff := Nat.add_le_add h1 h2

theorem labelBudget (m s t : Nat) (h : 2*s≤m) (ht : t≤m-s) :
    s+t≤m := by omega

theorem projectionPreservesOmission {W X : Type} (p : W → X)
    (good : W → Prop) (accept : X → Prop)
    (sound : ∀ w, good w → accept (p w))
    (none : ∀ x, ¬accept x) : ∀ w, ¬good w :=
  fun w hw => none (p w) (sound w hw)

#print axioms fairBet
#print axioms tagInjective
#print axioms anyAdviceHit
#print axioms accountBound
#print axioms addExceptions
#print axioms labelBudget
#print axioms projectionPreservesOmission
end Root2351
