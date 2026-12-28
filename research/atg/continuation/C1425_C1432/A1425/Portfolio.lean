import Std

-- Abstract diagonal and bridge logic. Native self-description, capped
-- conversion, physical runtime bounds and PV extraction external.
theorem certified_portfolio_diagonal
    {F C : Type} (listed : F → C → Prop) (cert : F → C → Prop)
    (yes : F → Prop)
    (rejectListed : ∀ f c, listed f c → cert f c → ¬ yes f)
    (hit : ∃ f c, listed f c ∧ cert f c ∧ yes f) : False := by
  obtain ⟨f,c,hl,hc,hy⟩ := hit
  exact rejectListed f c hl hc hy

theorem positive_negative_disjoint
    {F C W : Type} (cert : F → C → Prop) (valid : F → W → Prop)
    (sound : ∀ f c w, cert f c → ¬ valid f w) :
    ∀ f, (∃ c, cert f c) → ¬ ∃ w, valid f w := by
  rintro f ⟨c,hc⟩ ⟨w,hw⟩
  exact sound f c w hc hw

theorem binary_witness_bridge
    {D U F W Z : Type} (dec : D → U → Prop)
    (Qb : D → F → W → Z → Prop) (Qu : U → F → W → Z → Prop)
    (d : D) (probeF : F) (probeW : W)
    (totalB : ∀ f w, ∃ z, Qb d f w z)
    (extract : ∀ z, Qb d probeF probeW z → ∃ u, dec d u)
    (agree : ∀ u f w z, dec d u → Qb d f w z → Qu u f w z) :
    ∃ u, ∀ f w, ∃ z, Qu u f w z := by
  obtain ⟨z,hz⟩ := totalB probeF probeW
  obtain ⟨u,hu⟩ := extract z hz
  refine ⟨u,?_⟩
  intro f w
  obtain ⟨z',hz'⟩ := totalB f w
  exact ⟨z',agree u f w z' hu hz'⟩

theorem winning_forces_noncompact
    {I : Type} (small good : I → Prop)
    (winning : ¬∀ i, good i)
    (smallPass : ∀ i, small i → good i) : ¬∀ i, small i := by
  intro h
  exact winning (fun i => smallPass i (h i))

#print axioms certified_portfolio_diagonal
#print axioms positive_negative_disjoint
#print axioms binary_witness_bridge
#print axioms winning_forces_noncompact
