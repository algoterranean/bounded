import Std
namespace A2213
theorem success_split (p w r : Nat) (h : p ≤ w+r) : p*2 ≤ 4*(max w r) := by
 omega
theorem mixed_inverter (p w r s t : Nat) (hp : p ≤ w+r)
 (hw : w ≤ s) (hr : r ≤ t) : p ≤ s+t := by omega
theorem receipt_inverts {Y F W C : Type} (enc : Y → F)
 (Val : F → W → Prop) (Receipt : F → F → C → Prop)
 (decode : F → F → C → W → W) (extract : W → Y) (f : Y → Y)
 (transport : ∀ A G c w, Receipt A G c → Val G w → Val A (decode A G c w))
 (sound : ∀ y w, Val (enc y) w → f (extract w) = y)
 (y₁ y₂ : Y) (c : C) (w : W) (hc : Receipt (enc y₁) (enc y₂) c)
 (hw : Val (enc y₂) w) :
 f (extract (decode (enc y₁) (enc y₂) c w)) = y₁ :=
 sound y₁ _ (transport _ _ _ _ hc hw)
theorem witness_inverts {Y F W : Type} (enc : Y → F)
 (Val : F → W → Prop) (extract : W → Y) (f : Y → Y)
 (sound : ∀ y w, Val (enc y) w → f (extract w) = y)
 (y : Y) (w : W) (hw : Val (enc y) w) : f (extract w) = y :=
 sound y w hw
theorem public_coupling_transfer {X O : Type} (observe : X → O)
 (sampler : O → Bool) (a b : X) (eq : observe a = observe b) :
 sampler (observe a) = sampler (observe b) := by rw [eq]
#print axioms success_split
#print axioms mixed_inverter
#print axioms receipt_inverts
#print axioms witness_inverts
#print axioms public_coupling_transfer
end A2213
