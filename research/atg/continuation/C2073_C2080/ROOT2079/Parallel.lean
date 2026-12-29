import Std
namespace Root2079
theorem subset_one_small (n z o p e : Nat) (h : z+o=n)
 (bias : 2*o≤n+2*e) (agree : 2*(z+p)≤n+2*e) : p≤2*e := by omega
theorem subset_zero_small (n z o p e : Nat) (h : z+o=n)
 (bias : 2*z≤n+2*e) (agree : 2*(o+p)≤n+2*e) : p≤2*e := by omega
theorem two_predicate_mass (u p q e : Nat)
 (hp : p≤2*e) (hq : q≤2*e) (hu : u≤p+q) : u≤4*e := by omega
theorem no_two_round_win (n good possible e₁ e₂ : Nat)
 (hfirst : n≤2*good+2*e₁) (hcover : good≤possible)
 (hwin : possible≤4*e₂) : n≤2*e₁+8*e₂ := by omega
theorem replayable_rarity (r p₁ p₂ e₁ e₂ e₃ : Nat)
 (h₁ : r≤2*p₁+2*e₁) (h₂ : p₁≤2*p₂+2*e₂)
 (h₃ : p₂≤4*e₃) : r≤2*e₁+4*e₂+16*e₃ := by omega
theorem transport_mass (hidden p₁ p₂ obstruction e₁ e₂ e₃ : Nat)
 (h₁ : hidden≤2*p₁+2*e₁) (h₂ : p₁≤2*p₂+2*e₂)
 (h₃ : p₂≤obstruction+4*e₃) :
 hidden≤4*obstruction+2*e₁+4*e₂+16*e₃ := by omega
theorem infeasible_match {S : Type} (h : S → Bool) (P : Bool → S → Prop)
 (win : ∀ s, ¬P (h s) s) (b : Bool) (s : S) (p : P b s) : h s ≠ b := by
 intro hs; exact win s (hs ▸ p)
#print axioms subset_one_small
#print axioms subset_zero_small
#print axioms two_predicate_mass
#print axioms no_two_round_win
#print axioms replayable_rarity
#print axioms transport_mass
#print axioms infeasible_match
end Root2079
