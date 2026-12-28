import Std
namespace A1705
theorem shared_transport {F G J : Prop}
    (a : F → G) (b : G → J) (h : ¬J) : ¬F :=
  fun f => h (b (a f))
theorem ctrl_transport {F Ctrl G J : Prop}
    (split : F → Ctrl ∨ G) (ctrlNeg : ¬Ctrl)
    (shared : G → J) (h : ¬J) : ¬F := by
  intro f
  rcases split f with c | g
  · exact ctrlNeg c
  · exact h (shared g)
theorem catalog_neg {I : Type} (V : I → Prop)
    (hn : ∀ i, ¬V i) : ¬∃ i, V i := by
  rintro ⟨i,hi⟩
  exact hn i hi
theorem killed_xor {Sat Cert : Prop}
    (h : (Sat ∧ Cert) ∨ (¬Sat ∧ ¬Cert)) :
    ¬ ((Sat ∨ Cert) ∧ ¬(Sat ∧ Cert)) := by
  intro good
  rcases h with bad | ⟨hs,hc⟩
  · exact good.2 bad
  · rcases good.1 with s | c
    · exact hs s
    · exact hc c
#print axioms shared_transport
#print axioms ctrl_transport
#print axioms catalog_neg
#print axioms killed_xor
end A1705
