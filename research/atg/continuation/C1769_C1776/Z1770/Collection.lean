import Std
namespace Z1770
theorem no_window_bound {F W T S J : Type}
    (Val : F → W → Prop) (Valid : F → T → S → Prop) (size : T → Nat)
    (E : Nat → F) (inWin : F → Prop)
    (negE : ∀ B, ¬∃ w, Val (E B) w)
    (nf : ∀ B t s, Valid (E B) t s → B < size t)
    (winE : ∀ B, inWin (E B)) :
    ¬∃ B, ∀ f, inWin f → (∃ w, Val f w) ∨ ∃ t s, Valid f t s ∧ size t ≤ B := by
  intro ⟨B,h⟩
  rcases h (E B) (winE B) with hpos | ⟨t,s,hv,hb⟩
  · exact negE B hpos
  · exact (Nat.not_lt_of_ge hb) (nf B t s hv)

theorem materialized_readout_negative {F W T S : Type} (Val : F → W → Prop)
    (Valid : F → T → S → Prop) (Compact : Nat → S → Prop)
    (pos : F) (wp : W) (hp : Val pos wp)
    (E : Nat → F) (B : Nat)
    (carrier : ∀ n, n ≤ B → T)
    (project : ∀ w, Val (E B) w → ∃ n s, n ≤ B ∧ Compact n s)
    (recover : ∀ n (h : n ≤ B) s, Compact n s → Valid pos (carrier n h) s)
    (safe : ∀ f t s w, Valid f t s → Val f w → False) :
    ¬∃ w, Val (E B) w := by
  intro ⟨w,hw⟩
  obtain ⟨n,s,hn,hc⟩ := project w hw
  exact safe pos (carrier n hn) s wp (recover n hn s hc) hp

theorem extra_tags_excluded (current child extra : Nat)
    (hc : child < current) (he : current ≤ extra) : child ≠ extra := by omega

theorem extra_tags_persist (current child : Nat) (extra : List Nat)
    (h : ∀ e ∈ extra, current ≤ e) (hc : child < current) :
    ∀ e ∈ current :: extra, child ≤ e := by
  intro e he
  simp only [List.mem_cons] at he
  rcases he with rfl | he
  · exact Nat.le_of_lt hc
  · exact Nat.le_trans (Nat.le_of_lt hc) (h e he)

#print axioms no_window_bound
#print axioms materialized_readout_negative
#print axioms extra_tags_excluded
#print axioms extra_tags_persist
end Z1770

namespace Z1770
theorem partial_collection_impossible {F T : Type}
    (size : T → Nat) (inWin : F → Prop) (rel : F → T → Prop)
    (unbounded : ∀ B, ∃ f t, inWin f ∧ rel f t ∧ ∀ t', rel f t' → B < size t') :
    ¬∃ B, ∀ f, inWin f → (∃ t, rel f t) → ∃ t, rel f t ∧ size t ≤ B := by
  intro ⟨B,h⟩
  obtain ⟨f,t,hf,hr,hl⟩ := unbounded B
  obtain ⟨t',hr',hb⟩ := h f hf ⟨t,hr⟩
  exact (Nat.not_lt_of_ge hb) (hl t' hr')

theorem fixed_window_length_injection {F T : Type}
    (size : T → Nat) (code : Nat → F) (read : F → Nat)
    (inWin : F → Prop) (hcode : ∀ t, inWin (code (size t)))
    (hread : ∀ n, read (code n) = n)
    (grow : ∀ B, ∃ t, B < size t) :
    ∀ B, ∃ f t, inWin f ∧ read f = size t ∧
       ∀ t', read f = size t' → B < size t' := by
  intro B
  obtain ⟨t,ht⟩ := grow B
  refine ⟨code (size t),t,hcode t,hread _,?_⟩
  intro t' he
  rw [hread] at he
  omega

#print axioms partial_collection_impossible
#print axioms fixed_window_length_injection
end Z1770
