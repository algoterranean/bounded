import Std
/-! Elementary semantic core of a finite exposed-wire cut. Exact physical
raw compiler/witness verification audited separately in Python. -/
namespace ATG.PaperII.FiniteCut1529
variable {I S W : Type}
def Refined (V : I → W → Prop) (sig : I → W → S) (i : I) (s : S) : Prop :=
  ∃ w, V i w ∧ sig i w = s

/-- Any cross constraint on the signature tuple, including nonmonotone
Boolean operations, gives a positive lattice expression in refined atoms. -/
theorem exact_cut (V : I → W → Prop) (sig : I → W → S)
    (C : (I → S) → Prop) :
    (∃ ws : I → W, (∀ i, V i (ws i)) ∧ C (fun i => sig i (ws i))) ↔
    (∃ s : I → S, C s ∧ ∀ i, Refined V sig i (s i)) := by
  constructor
  · rintro ⟨ws,hv,hc⟩
    exact ⟨_,hc,fun i => ⟨ws i,hv i,rfl⟩⟩
  · rintro ⟨s,hc,hs⟩
    classical
    let ws : I → W := fun i => Classical.choose (hs i)
    have hv : ∀ i, V i (ws i) := fun i => (Classical.choose_spec (hs i)).1
    have he : (fun i => sig i (ws i)) = s := funext fun i => (Classical.choose_spec (hs i)).2
    exact ⟨ws,hv,he ▸ hc⟩

theorem no_mask (V : I → W → Prop) (sig : I → W → S)
    (C : (I → S) → Prop) (A : Prop)
    (mask : I → S → Bool)
    (blocked : ∀ s, C s → ∃ i, mask i (s i) = false)
    (guard : ∀ i s, mask i s = false → Refined V sig i s → A)
    (omitted : ¬ A) :
    ¬ ∃ ws : I → W, (∀ i, V i (ws i)) ∧ C (fun i => sig i (ws i)) := by
  intro h
  obtain ⟨s,hc,hs⟩ := (exact_cut V sig C).mp h
  obtain ⟨i,hi⟩ := blocked s hc
  exact omitted (guard i (s i) hi (hs i))

theorem yes_mask (V : I → W → Prop) (sig : I → W → S)
    (C : (I → S) → Prop) (mask : I → S → Bool)
    (realize : ∀ i s, mask i s = true → Refined V sig i s)
    (chosen : ∃ s, C s ∧ ∀ i, mask i (s i) = true) :
    ∃ ws : I → W, (∀ i, V i (ws i)) ∧ C (fun i => sig i (ws i)) := by
  obtain ⟨s,hc,hs⟩ := chosen
  exact (exact_cut V sig C).mpr ⟨s,hc,fun i => realize i (s i) (hs i)⟩

#print axioms exact_cut
#print axioms no_mask
#print axioms yes_mask
end ATG.PaperII.FiniteCut1529
