import Std
namespace Carrier

theorem later_nonce {F N : Type} (old : Nat → F → Prop)
    (accept : F → N → Prop) (width : N → Nat) (threshold : Nat → Nat)
    (i : Nat) (f : F)
    (fresh : ∀ j, j ≤ i → ¬ old j f)
    (mono : ∀ j, i ≤ j → threshold i ≤ threshold j)
    (confine : ∀ r, accept f r → ∃ j, old j f ∧ threshold j ≤ width r) :
    ∀ r, accept f r → threshold i ≤ width r := by
  intro r hr
  obtain ⟨j,hj,hw⟩ := confine r hr
  have hnot : ¬ j ≤ i := fun hji => fresh j hji hj
  have hij : i ≤ j := by omega
  exact Nat.le_trans (mono j hij) hw

theorem no_carrier {C : Type} (accepted : C → Prop)
    (nonce branches : C → Nat) (b x h : Nat)
    (hb : b ≤ x) (hx : x < h)
    (floor : ∀ c, accepted c → h ≤ nonce c)
    (count : ∀ c, accepted c → nonce c ≤ branches c) :
    ¬ ∃ c, accepted c ∧ branches c ≤ b := by
  intro hc
  obtain ⟨c,ha,hl⟩ := hc
  have := Nat.le_trans (floor c ha) (Nat.le_trans (count c ha) (Nat.le_trans hl hb))
  omega

theorem raw_cap_failure {C : Type} (accepted : C → Prop)
    (nonce len : C → Nat) (f k h : Nat)
    (big : (f+2)^k < h)
    (floor : ∀ c, accepted c → h ≤ nonce c)
    (paid : ∀ c, accepted c → nonce c ≤ len c) :
    ∀ c, accepted c → (f+2)^k < len c := by
  intro c ha
  exact Nat.lt_of_lt_of_le big (Nat.le_trans (floor c ha) (paid c ha))

theorem key_fresh {F W : Type} (enc : W → F) (old : List W) (w : W)
    (inj : Function.Injective enc) (hw : w ∉ old) :
    enc w ∉ old.map enc := by
  intro h
  obtain ⟨v,hv,he⟩ := List.mem_map.mp h
  exact hw (inj he ▸ hv)

theorem threshold_count (n h stages : Nat)
    (hn : n ≤ stages*h) (target : Nat) (big : stages*target < n) : target < h := by
  have hnot : ¬ h ≤ target := by
    intro hh
    have hle : stages*h ≤ stages*target := Nat.mul_le_mul_left stages hh
    omega
  omega

#print axioms later_nonce
#print axioms no_carrier
#print axioms raw_cap_failure
#print axioms key_fresh
#print axioms threshold_count
end Carrier
