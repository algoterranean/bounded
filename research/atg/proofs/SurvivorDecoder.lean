import Std
/-! Abstract finite core of the E316 simultaneous switching decoder.
The owner condition is the conclusion of the geometric component argument;
the advice-selection condition represents a separately proved existence of
an edge in a contained term of an unresolved child. Neither is asserted
unconditionally here. -/
namespace ATGSurvivorDecoder

def survivors (owner : Nat → Nat) (ws : List Nat) : List Nat → List Nat
  | [] => ws
  | p :: ps => survivors owner (ws.erase (owner p)) ps

theorem survivorBound (owner : Nat → Nat) (ws removed : List Nat) :
    ws.length ≤ (survivors owner ws removed).length + removed.length := by
  induction removed generalizing ws with
  | nil => simp [survivors]
  | cons p ps ih =>
    have h := ih (ws.erase (owner p))
    have er : ws.length ≤ (ws.erase (owner p)).length + 1 := by
      rw [List.length_erase]
      split <;> omega
    simp only [survivors, List.length_cons]
    omega

theorem survivorMem (owner : Nat → Nat) (ws removed : List Nat)
    (hnd : ws.Nodup) (w : Nat) :
    w ∈ survivors owner ws removed ↔
      w ∈ ws ∧ ∀ p, p ∈ removed → w ≠ owner p := by
  induction removed generalizing ws with
  | nil => simp [survivors]
  | cons p ps ih =>
    simp only [survivors, ih (ws.erase (owner p)) (hnd.erase (owner p)),
      hnd.mem_erase_iff, List.mem_cons]
    constructor
    · rintro ⟨⟨hn, hw⟩, hs⟩
      refine ⟨hw, ?_⟩
      intro q hq
      cases hq with
      | inl h => subst q; exact hn
      | inr h => exact hs q h
    · rintro ⟨hw, h⟩
      exact ⟨⟨h p (Or.inl rfl), hw⟩, fun q hq => h q (Or.inr hq)⟩

theorem existsSurviving (owner : Nat → Nat) (ws removed : List Nat)
    (hnd : ws.Nodup) (hshort : removed.length < ws.length)
    (need : Nat → Nat → Prop)
    (howner : ∀ w p, w ∈ ws → need w p → owner p = w) :
    ∃ w, w ∈ ws ∧ ∀ p, need w p → p ∉ removed := by
  have h := survivorBound owner ws removed
  have hp : 0 < (survivors owner ws removed).length := by omega
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hp)
  obtain ⟨hw', hn⟩ := (survivorMem owner ws removed hnd w).mp hw
  refine ⟨w, hw', ?_⟩
  intro p hneed hmem
  exact (hn p hmem) (howner w p hw' hneed).symm

/-- One step: choose a surviving tagged witness, then use the unresolved
child advice to expose an edge outside the retained set in the current
graph. The edge's full path must be free and not previously deleted.
Edges and path identifiers are Nat; need tracks paths of unretained edges. -/
theorem decoderStep (owner path : Nat → Nat) (ws removed : List Nat)
    (hnd : ws.Nodup) (hshort : removed.length < ws.length)
    (need : Nat → Nat → Prop)
    (howner : ∀ w p, w ∈ ws → need w p → owner p = w)
    (retained free : Nat → Prop)
    (selectEdge : ∀ w, w ∈ ws → (∀ p, need w p → p ∉ removed) →
      ∃ e, (retained e ∨ path e ∉ removed) ∧ ¬ retained e ∧ free (path e)) :
    ∃ p, free p ∧ p ∉ removed := by
  obtain ⟨w, hw, hs⟩ := existsSurviving owner ws removed hnd hshort need howner
  obtain ⟨e, hc, hn, hf⟩ := selectEdge w hw hs
  refine ⟨path e, hf, ?_⟩
  exact hc.resolve_left hn

/-- Iterate the decoder starting with an arbitrary valid prefix. In
particular, an empty prefix permits ws.length distinct free paths. -/
theorem decoderRun (owner path : Nat → Nat) (ws : List Nat)
    (hnd : ws.Nodup)
    (need : Nat → Nat → Prop)
    (howner : ∀ w p, w ∈ ws → need w p → owner p = w)
    (retained free : Nat → Prop)
    (selectEdge : ∀ (removed : List Nat) w, w ∈ ws →
      (∀ p, need w p → p ∉ removed) →
      ∃ e, (retained e ∨ path e ∉ removed) ∧ ¬ retained e ∧ free (path e))
    (k : Nat) (removed : List Nat)
    (hr : removed.Nodup) (hfree : ∀ p, p ∈ removed → free p)
    (hbudget : k + removed.length ≤ ws.length) :
    ∃ final : List Nat, final.Nodup ∧ final.length = k + removed.length ∧
      (∀ p, p ∈ final → free p) ∧ (∀ p, p ∈ removed → p ∈ final) := by
  induction k generalizing removed with
  | zero =>
    refine ⟨removed, hr, ?_, hfree, fun _ h => h⟩
    simp
  | succ k ih =>
    have hshort : removed.length < ws.length := by omega
    obtain ⟨p, hf, hfresh⟩ := decoderStep owner path ws removed hnd hshort
      need howner retained free (selectEdge removed)
    have hr' : (p :: removed).Nodup := List.nodup_cons.mpr ⟨hfresh, hr⟩
    have hfree' : ∀ q, q ∈ p :: removed → free q := by
      intro q hq
      rcases List.mem_cons.mp hq with h | h
      · subst q; exact hf
      · exact hfree q h
    have hbudget' : k + (p :: removed).length ≤ ws.length := by
      simp only [List.length_cons]; omega
    obtain ⟨final, hn, hl, hff, he⟩ := ih (p :: removed) hr' hfree' hbudget'
    refine ⟨final, hn, ?_, hff, ?_⟩
    · simp only [List.length_cons] at hl; omega
    · intro q hq
      exact he q (List.mem_cons.mpr (Or.inr hq))

/-- Cardinality conclusion at an empty decoder prefix. -/
theorem recoverDistinctFreePaths (owner path : Nat → Nat) (ws : List Nat)
    (hnd : ws.Nodup) (need : Nat → Nat → Prop)
    (howner : ∀ w p, w ∈ ws → need w p → owner p = w)
    (retained free : Nat → Prop)
    (selectEdge : ∀ (removed : List Nat) w, w ∈ ws →
      (∀ p, need w p → p ∉ removed) →
      ∃ e, (retained e ∨ path e ∉ removed) ∧ ¬ retained e ∧ free (path e)) :
    ∃ recovered : List Nat, recovered.Nodup ∧ recovered.length = ws.length ∧
      (∀ p, p ∈ recovered → free p) := by
  obtain ⟨recovered, hn, hl, hf, _⟩ := decoderRun owner path ws hnd need
    howner retained free selectEdge ws.length [] (by simp) (by simp) (by simp)
  exact ⟨recovered, hn, by simpa using hl, hf⟩

end ATGSurvivorDecoder
#print axioms ATGSurvivorDecoder.recoverDistinctFreePaths
