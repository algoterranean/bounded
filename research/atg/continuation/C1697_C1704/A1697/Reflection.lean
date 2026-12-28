import Std
namespace A1697
theorem protected_reflection {W C B Proof R : Prop}
    (lift : W → C → B)
    (sound : Proof → ¬ B) (cert : C)
    (accepted : Proof → R) (omitR : ¬R) :
    ¬(W ∧ Proof) ∧ ¬Proof := by
  constructor
  · rintro ⟨w,p⟩
    exact sound p (lift w cert)
  · intro p
    exact omitR (accepted p)
theorem positive_mismatch {AmbientSat AmbientCert RepSat RepCert : Prop}
    (xor : ¬(RepSat ∧ RepCert)) :
    AmbientSat → AmbientCert → ¬RepSat ∨ ¬RepCert := by
  intro _ _
  by_cases hs : RepSat
  · exact Or.inr (fun hc => xor ⟨hs,hc⟩)
  · exact Or.inl hs
theorem negative_mismatch {AmbientSat AmbientCert RepF RepSat RepCert : Prop}
    (satEmbedding : RepSat → AmbientSat)
    (certEmbedding : RepCert → AmbientCert)
    (complete : RepF → RepSat ∨ RepCert)
    (hn : ¬AmbientSat) (hc : ¬AmbientCert) : ¬RepF := by
  intro hf
  rcases complete hf with hs | hcert
  · exact hn (satEmbedding hs)
  · exact hc (certEmbedding hcert)
theorem bounded_exists_restrict {α : Type} (P Small Cap : α → Prop)
    (h : ∀ x, Cap x → Small x) :
    (∃ x, Cap x ∧ P x) ↔ ∃ x, Small x ∧ Cap x ∧ P x := by
  constructor
  · rintro ⟨x,hc,hp⟩
    exact ⟨x,h x hc,hc,hp⟩
  · rintro ⟨x,_,hc,hp⟩
    exact ⟨x,hc,hp⟩
#print axioms protected_reflection
#print axioms positive_mismatch
#print axioms negative_mismatch
#print axioms bounded_exists_restrict
end A1697
