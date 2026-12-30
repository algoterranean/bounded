import Std
namespace G1932

theorem nonce_product (a b : Nat) : 2^(a+b) = 2^a * 2^b := Nat.pow_add 2 a b

theorem retained_range {A R : Type} (words : List A) (decode : A → R) (h : Nat)
    (bound : words.length ≤ 2^(h+1)) : (words.map decode).length ≤ 2^(h+1) := by
  simpa using bound

theorem forced_positive {W C : Type} (Val : W → Prop) (Negative : C → Prop)
    (safe : ∀ c, Negative c → ∀ w, ¬Val w)
    (lift : ∃ w, Val w) : ∀ c, ¬Negative c := by
  intro c hc
  obtain ⟨w,hw⟩ := lift
  exact safe c hc w hw

theorem all_records_exposed {I W C : Type} (Val : W → Prop)
    (Accepted : I → C → Prop) (proj : W → I → C)
    (sound : ∀ w, Val w → ∀ i, Accepted i (proj w i))
    (w : W) (hw : Val w) : ∀ i, ∃ c, Accepted i c :=
  fun i => ⟨proj w i,sound w hw i⟩

theorem smaller_changes_record {W R : Type} (decode : W → R) (earlier : W → W → Prop)
    (w : W) (zeroFreeMin : ∀ z, decode z = decode w → ¬earlier z w)
    (z : W) (hz : earlier z w) : decode z ≠ decode w :=
  fun h => zeroFreeMin z h hz

#print axioms nonce_product
#print axioms retained_range
#print axioms forced_positive
#print axioms all_records_exposed
#print axioms smaller_changes_record
end G1932
