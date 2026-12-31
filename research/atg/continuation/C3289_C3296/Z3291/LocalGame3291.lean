import Std
namespace ATG.LocalGame3291

/-- Factorwise local universal challenges.  Surjectivity is required
for each actual projection of the globally allowed challenge words. -/
theorem local_universal {I B C W : Type}
    (proj:I→B→C) (legal:I→C→Prop)
    (onto:∀ i c,legal i c→∃ b,proj i b=c)
    (sound:∀ i b,legal i (proj i b))
    (V:I→C→W→Prop) :
    (∀ b i,∃ w,V i (proj i b) w) ↔
      ∀ i c, legal i c→∃ w,V i c w := by
  constructor
  · intro h i c hc
    obtain ⟨b,hb⟩:=onto i c hc
    rw [←hb]
    exact h b i
  · intro h b i
    exact h i _ (sound i b)

/-- One signed table stores actual positive witnesses. -/
theorem local_mask {I B C W : Type}
    (proj:I→B→C) (legal:I→C→Prop)
    (onto:∀ i c,legal i c→∃ b,proj i b=c)
    (sound:∀ i b,legal i (proj i b))
    (V:I→C→W→Prop)(bit:I→C→Bool)(wit:I→C→W)
    (hs:∀ i c,bit i c=true→V i c (wit i c))
    (hc:∀ i c w,V i c w→bit i c=true) :
    (∀ b i,∃ w,V i (proj i b) w) ↔
      ∀ i c, legal i c→bit i c=true := by
  rw [local_universal proj legal onto sound V]
  constructor
  · intro h i c hleg
    obtain ⟨w,hw⟩:=h i c hleg
    exact hc i c w hw
  · intro h i c hleg
    exact ⟨wit i c,hs i c (h i c hleg)⟩

/-- Positive result gives a single finite-table witness selector,
not merely independent existential claims. -/
theorem all_challenges_selector {I B C W : Type}
    (proj:I→B→C) (legal:I→C→Prop)
    (sound:∀ i b,legal i (proj i b))
    (V:I→C→W→Prop)(bit:I→C→Bool)(wit:I→C→W)
    (hs:∀ i c,bit i c=true→V i c (wit i c))
    (h:∀ i c,legal i c→bit i c=true) :
    ∀ b i,V i (proj i b) (wit i (proj i b)) :=
  fun b i=>hs i _ (h i _ (sound i b))

/-- Without local projection surjectivity local enumeration can fail. -/
theorem restricted_projection_counterexample :
    (∀ b:Unit, (fun c:Bool=>c=false) ((fun _:Unit=>false) b)) ∧
    ¬(∀ c:Bool,(fun c:Bool=>c=false) c) := by
  constructor
  · intro b; rfl
  · intro h
    exact Bool.noConfusion (h true)

#print axioms local_universal
#print axioms local_mask
#print axioms all_challenges_selector
#print axioms restricted_projection_counterexample
end ATG.LocalGame3291
