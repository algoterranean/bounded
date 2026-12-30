import Std
namespace Z1798
theorem virtual_branch {Q Obs F A Recipe : Type}
    (obs : Q → Obs) (query : Q → F) (decoder : Obs → F)
    (recipe : Obs → Recipe) (build : Q → Recipe → A)
    (Valid : Q → F → A → Prop)
    (factor : ∀ q, query q = decoder (obs q))
    (covered : ∀ q y, obs q = y → Valid q (decoder y) (build q (recipe y)))
    (q : Q) : Valid q (query q) (build q (recipe (obs q))) := by
  rw [factor]
  exact covered q (obs q) rfl

theorem adaptive_replay {Q Obs F A Recipe : Type}
    (obs : Q → List A → Obs) (query : Q → List A → F)
    (decoder : List A → Obs → F)
    (build : Q → Recipe → A) (pick : List A → Obs → Recipe)
    (Valid : Q → F → A → Prop)
    (factor : ∀ q h, query q h = decoder h (obs q h))
    (cover : ∀ q h, Valid q (decoder h (obs q h)) (build q (pick h (obs q h))))
    (q : Q) (h : List A) :
    Valid q (query q h) (build q (pick h (obs q h))) := by
  rw [factor]
  exact cover q h

theorem fixed_slot_record {Q Key Slot Token Rec F : Type}
    (slot : Q → Slot → Key) (Auth : Key → F → Token → Prop)
    (build : Q → Slot → F → Token → Rec)
    (Check : Q → F → Rec → Prop)
    (sound_build : ∀ q i f t, Auth (slot q i) f t → Check q f (build q i f t))
    (q : Q) (i : Slot) (k : Key) (f : F) (t : Token)
    (filled : slot q i = k) (auth : Auth k f t) :
    Check q f (build q i f t) := by
  apply sound_build
  rw [filled]
  exact auth

theorem enumerate_bound (r c : Nat) : (2^r)*(2^c) = 2^(r+c) := by
  rw [Nat.pow_add]

#print axioms virtual_branch
#print axioms adaptive_replay
#print axioms fixed_slot_record
#print axioms enumerate_bound
end Z1798
