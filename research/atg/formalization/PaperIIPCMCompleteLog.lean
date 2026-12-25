import PaperIIPCMDovetail

/-! Full macro event log, including numeric outputs. The numeric step is
a bounded execution interface; soundness and convergence completeness
are explicit and no test for undefined partial computations is used. -/
namespace ATG.PaperII.PCMCompleteLog
open PCMFiniteLog PCMDovetail

variable (S : Nat → Nat → Bool)
variable (Q : Nat → Nat → Word → Word → Bool)
variable (V : Word → Word → Bool) (h : Nat → Nat → Word)
variable (b : Nat → Nat → Option Nat)
variable (step : Nat → Nat → Nat → Option Nat)

theorem rowSeen_mono {r j s t : Nat} (hst : s ≤ t)
    (hs : rowSeen S Q V h r j s = true) :
    rowSeen S Q V h r j t = true := by
  obtain ⟨e,he,hp⟩ := List.any_eq_true.mp hs
  unfold rowSeen
  apply List.any_eq_true.mpr
  refine ⟨e,?_,hp⟩
  obtain ⟨u,hu,he'⟩ := List.mem_flatMap.mp he
  exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr (by have := List.mem_range.mp hu; omega),he'⟩

theorem numericRound_sound
    (sound : ∀ r j t B, step r j t = some B → b r j = some B)
    {s r j B : Nat}
    (hm : Event.numeric r j B ∈ numericRound S Q V h step s) :
    b r j = some B := by
  unfold numericRound at hm
  obtain ⟨r',_,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨j',_,he⟩ := List.mem_filterMap.mp hm
  split at he
  · cases hh : (List.range (s+1)).findSome? (step r' j') with
    | none => simp [hh] at he
    | some B' =>
      simp [hh] at he
      rcases he with ⟨rfl,rfl,rfl⟩
      obtain ⟨xs,t,ys,_,ht,_⟩ := List.findSome?_eq_some_iff.mp hh
      exact sound _ _ _ _ ht
  · contradiction

theorem numericRound_complete
    (sound : ∀ r j t B, step r j t = some B → b r j = some B)
    (complete : ∀ r j B, b r j = some B → ∃ t, step r j t = some B)
    {r j B : Nat} (hc : ∃ m, conflict S Q V h r j m)
    (hb : b r j = some B) :
    ∃ s, Event.numeric r j B ∈ numericRound S Q V h step s := by
  obtain ⟨m,hm⟩ := hc
  obtain ⟨u,hu⟩ := conflictsThrough_complete S Q V h hm
  obtain ⟨t,ht⟩ := complete r j B hb
  let s := max (max r j) (max u t)
  have hs : rowSeen S Q V h r j s = true :=
    rowSeen_mono S Q V h (by dsimp [s]; omega) (rowSeen_of_conflict S Q V h hu)
  refine ⟨s,List.mem_flatMap.mpr ⟨r,by simp [s]; omega,?_⟩⟩
  apply List.mem_filterMap.mpr
  refine ⟨j,by simp [s]; omega,?_⟩
  rw [if_pos hs]
  have hmem : t ∈ List.range (s+1) := by simp [s]; omega
  cases hh : (List.range (s+1)).findSome? (step r j) with
  | none =>
    have hh' := List.findSome?_eq_none_iff.mp hh t hmem
    rw [ht] at hh'
    contradiction
  | some B' =>
    obtain ⟨xs,v,ys,_,hv,_⟩ := List.findSome?_eq_some_iff.mp hh
    have heb := sound _ _ _ _ hv
    rw [hb] at heb
    simp_all

theorem logAt_conflict_sound {s r j m : Nat}
    (hm : Event.conflict r j m ∈ logAt S Q V h step s) :
    conflict S Q V h r j m := by
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hm
  simp only [round,List.mem_append] at hu
  rcases hu with (hu|hu)|hu
  · simp at hu
  · exact candidate_sound S Q V h ((conflictRound_iff S Q V h).mp hu).2.2.2
  · unfold numericRound at hu
    obtain ⟨a,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨c,_,hu⟩ := List.mem_filterMap.mp hu
    split at hu
    · cases hh : (List.range (u+1)).findSome? (step a c) <;> simp [hh] at hu
    · contradiction

theorem logAt_conflict_complete {r j m : Nat}
    (hc : conflict S Q V h r j m) :
    ∃ s, Event.conflict r j m ∈ logAt S Q V h step s := by
  obtain ⟨s,hs⟩ := conflictsThrough_complete S Q V h hc
  obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.mp hs
  exact ⟨s,List.mem_flatMap.mpr ⟨u,hu,by simp [round,hu']⟩⟩

theorem logAt_numeric_sound
    (sound : ∀ r j t B, step r j t = some B → b r j = some B)
    {s r j B : Nat}
    (hm : Event.numeric r j B ∈ logAt S Q V h step s) :
    b r j = some B := by
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hm
  simp only [round,List.mem_append] at hu
  rcases hu with (hu|hu)|hu
  · simp at hu
  · simp [conflictRound] at hu
  · exact numericRound_sound S Q V h b step sound hu

def macroLog
    (sound : ∀ r j t B, step r j t = some B → b r j = some B)
    (complete : ∀ r j B, b r j = some B → ∃ t, step r j t = some B) :
    Log (conflict S Q V h) b where
  logAt := logAt S Q V h step
  prefix_mono _ _ hs := log_mono S Q V h step hs
  conflict_sound _ _ _ _ h := logAt_conflict_sound S Q V _ step h
  conflict_complete _ _ _ h := logAt_conflict_complete S Q V _ step h
  numeric_sound _ _ _ _ h := logAt_numeric_sound S Q V _ b step sound h
  numeric_complete _ _ _ hc hb := by
    obtain ⟨s,hs⟩ := numericRound_complete S Q V h b step sound complete hc hb
    exact ⟨s,List.mem_flatMap.mpr ⟨s,by simp,by simp [round,hs]⟩⟩
  enum_complete r := ⟨r,List.mem_flatMap.mpr ⟨r,by simp,by simp [round]⟩⟩

#print axioms numericRound_sound
#print axioms numericRound_complete
#print axioms logAt_conflict_sound
#print axioms logAt_conflict_complete
#print axioms logAt_numeric_sound
#print axioms macroLog
end ATG.PaperII.PCMCompleteLog
