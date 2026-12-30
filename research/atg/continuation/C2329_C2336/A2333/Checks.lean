import Std
namespace A2333
def hybridReply {F W : Type} (low : F → Bool) (truth : F → Option W)
    (query : F → Option W) (f : F) : Option W :=
  if low f then truth f else query f

theorem low_reply_stable {F W : Type} (low : F → Bool) (truth : F → Option W)
    (a b : F → Option W) (f : F) (h : low f=true) :
    hybridReply low truth a f=hybridReply low truth b f := by
  simp [hybridReply,h]

theorem low_complete {F W : Type} (low : F → Bool) (truth : F → Option W)
    (query : F → Option W) (valid : F → W → Prop)
    (cover : ∀ f w, valid f w → ∃ v, truth f=some v ∧ valid f v)
    (f : F) (w : W) (hl : low f=true) (hw : valid f w) :
    ∃ v, hybridReply low truth query f=some v ∧ valid f v := by
  obtain ⟨v,hv,hg⟩ := cover f w hw
  exact ⟨v,by simp [hybridReply,hl,hv],hg⟩

theorem offending_high {F W : Type} (low : F → Bool) (truth : F → Option W)
    (query : F → Option W) (valid : F → W → Prop)
    (cover : ∀ f w, valid f w → ∃ v, truth f=some v ∧ valid f v)
    (f : F) (w : W) (hw : valid f w) (miss : hybridReply low truth query f=none) :
    low f=false := by
  cases hl:low f
  · rfl
  · obtain ⟨v,hit,_⟩ := low_complete low truth query valid cover f w hl hw
    rw [hit] at miss
    contradiction

theorem stable_full_observation {F C V : Type} (low : F → Bool)
    (replay : C → F → V) (high1 high2 : C → F → V)
    (code : C) (f : F) (h : low f=true) :
    (if low f then replay code f else high1 code f) =
    (if low f then replay code f else high2 code f) := by simp [h]

theorem binary_gain (suffixOld suffixNew cap : Nat)
    (hO : suffixOld < cap) :
    suffixOld < cap + suffixNew := by omega

theorem paid_log_bound (d logRaw startup perInput : Nat)
    (h : startup ≤ (d-perInput)*logRaw) (hp : perInput≤d) :
    startup + perInput*logRaw ≤ d*logRaw := by
  have he : (d-perInput)+perInput=d := by omega
  calc
    startup+perInput*logRaw ≤ (d-perInput)*logRaw+perInput*logRaw :=
      Nat.add_le_add_right h _
    _ = d*logRaw := by rw [← Nat.add_mul,he]

#print axioms low_reply_stable
#print axioms low_complete
#print axioms offending_high
#print axioms stable_full_observation
#print axioms binary_gain
#print axioms paid_log_bound
end A2333
