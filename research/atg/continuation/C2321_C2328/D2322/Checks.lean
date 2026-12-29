import Std
namespace D2322

-- If every actual upgrade witness has a decoder hit in the finite paid
-- channel enumeration, an earlier NO cannot coexist with that later hit.
theorem prehit_catches_upgrade {F W S : Type} (Val : F → W → Prop)
    (decode : F → S → W) (alphabet : List S) (f : F)
    (no : ∀ s ∈ alphabet, ¬ Val f (decode f s))
    (actual : S) (ha : actual ∈ alphabet) (hv : Val f (decode f actual)) : False :=
  no actual ha hv

theorem decoder_list_catches_upgrade {F W S : Type} (Val : F → W → Prop)
    (decode : F → S → List W) (alphabet : List S) (f : F)
    (no : ∀ s ∈ alphabet, ∀ w ∈ decode f s, ¬ Val f w)
    (actual : S) (ha : actual ∈ alphabet) (w : W)
    (hw : w ∈ decode f actual) (hv : Val f w) : False :=
  no actual ha w hw hv

theorem product_channel_membership {A B : Type} (as : List A) (bs : List B)
    (a : A) (b : B) (ha : a ∈ as) (hb : b ∈ bs) : (a,b) ∈ as.flatMap (fun x => bs.map (fun y => (x,y))) := by
  apply List.mem_flatMap.mpr
  exact ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem local_residue_zero (p c x y : Int) (h : (x-y) % p = 0) :
    (c*x-c*y) % p = 0 := by
  rw [←Int.mul_sub,Int.mul_emod,h,Int.mul_zero]
  simp

theorem coordinate_budget (r h m n : Nat) (hsize : r+h ≤ m) (hfit : m ≤ n) : r+h ≤ n :=
  Nat.le_trans hsize hfit

theorem fixed_slots_paid (a b k N : Nat) (h : a ≤ N^k) (g : b ≤ N^k) :
    a*b ≤ N^(k+k) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul h g

#print axioms prehit_catches_upgrade
#print axioms decoder_list_catches_upgrade
#print axioms product_channel_membership
#print axioms local_residue_zero
#print axioms coordinate_budget
#print axioms fixed_slots_paid
end D2322
