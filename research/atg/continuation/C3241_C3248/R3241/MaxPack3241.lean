import Std
namespace ATG.MaxPack3241

variable {T P I W : Type}

theorem maximal_exact (Legal : T → P → Prop) (Mark : P → I → Prop)
    (Val : T → I → W → Prop) (count : P → Nat) (t : T) (p : P)
    (hleg : Legal t p)
    (hmax : ∀ t' p', Legal t' p' → count p' ≤ count p)
    (append_ : ∀ t' p' i w, Legal t' p' → ¬ Mark p' i → Val t' i w →
       ∃ p'', Legal t' p'' ∧ count p' < count p'')
    (i : I) (w : W) (hv : Val t i w) : Mark p i := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨p',hp',hl⟩ := append_ t p i w hleg h hv
  exact (Nat.not_lt_of_ge (hmax t p' hp')) hl

theorem exact_mask (Legal : T → P → Prop) (Mark : P → I → Prop)
    (Val : T → I → W → Prop) (count : P → Nat) (t : T) (p : P)
    (hleg : Legal t p)
    (hmax : ∀ t' p', Legal t' p' → count p' ≤ count p)
    (sound : ∀ t' p' i, Legal t' p' → Mark p' i → ∃ w, Val t' i w)
    (append_ : ∀ t' p' i w, Legal t' p' → ¬ Mark p' i → Val t' i w →
       ∃ p'', Legal t' p'' ∧ count p' < count p'') :
    ∀ i, Mark p i ↔ ∃ w, Val t i w := by
  intro i
  constructor
  · exact sound t p i hleg
  · rintro ⟨w,hw⟩
    exact maximal_exact Legal Mark Val count t p hleg hmax append_ i w hw

theorem singleton_zero (Branch : T → Prop) (Valid : T → W → Prop)
    (Pack : T → P → Prop) (count : P → Nat)
    (hmax : ∀ t p, Branch t → Pack t p → count p ≤ 0)
    (add : ∀ t w, Branch t → Valid t w →
      ∃ p, Pack t p ∧ count p = 1) :
    ∀ t w, Branch t → ¬ Valid t w := by
  intro t w ht hw
  obtain ⟨p,hp,he⟩ := add t w ht hw
  have h := hmax t p ht hp
  omega

theorem compressed_sound {F C : Type} (Emit : C → F → Prop)
    (NoSat : C → Prop) (Sat : F → Prop)
    (hb : ∀ c f, NoSat c → Emit c f → ¬Sat f)
    (c : C) (f : F) (hn : NoSat c) (he : Emit c f) : ¬Sat f :=
  hb c f hn he

theorem keep_extension (Branch : T → Prop) (GoodReceipt : T → W → Prop)
    (hne : ∃ t, Branch t) (extend_ : ∀ t, Branch t → ∃ w, GoodReceipt t w) :
    ∃ t w, Branch t ∧ GoodReceipt t w := by
  obtain ⟨t,ht⟩ := hne
  obtain ⟨w,hw⟩ := extend_ t ht
  exact ⟨t,w,ht,hw⟩

#print axioms maximal_exact
#print axioms exact_mask
#print axioms singleton_zero
#print axioms compressed_sound
#print axioms keep_extension
end ATG.MaxPack3241
