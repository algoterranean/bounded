import PaperIIPCMExecutable

/-! The actual learner prefix is monotone. Its single latest prefix contains
all earlier discoveries and every earlier numerical answer (the latter
unique by actual native numeric soundness). This removes nested prefix
recomputation without changing any event, round, or permit definition. -/
namespace ATG.PaperII.PCMLogOnePrefix
open PCMLiteralLearner PCMExecutable PCMFiniteLog

theorem observe_exact (r j s:Nat) :
    observed r j s=(List.range (s+1)).filter (fun m=>discover r j m s) := by
  unfold observed
  congr 1
  funext m
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨t,ht,hd⟩
    have hh : Event.conflict r j m∈logAt t:=of_decide_eq_true hd
    exact decide_eq_true (actualLog.prefix_mono t s (by omega) _ hh)
  · intro hd
    exact ⟨s,by omega,hd⟩

theorem answered_mem (r j s B:Nat) :
    answer r j s=some B ↔ Event.numeric r j B ∈ logAt s := by
  constructor
  · intro h
    obtain ⟨xs,e,ys,he,hr,_⟩ := List.findSome?_eq_some_iff.mp h
    rw [readNumeric_exact hr] at he
    rw [he]
    simp
  · intro hm
    cases h:answer r j s with
    | none =>
      have hz:=List.findSome?_eq_none_iff.mp h _ hm
      simp [readNumeric] at hz
    | some b =>
      have hb:=answered_sound actualLog (show answered actualLog r j s=some b from h)
      have hB:=actualLog.numeric_sound s r j B hm
      rw [hB] at hb
      exact congrArg some (Option.some.inj hb).symm

theorem known_exact (r j s:Nat) : known r j s=answer r j s := by
  cases h:known r j s with
  | none =>
    cases hs:answer r j s with
    | none=>rfl
    | some B=>
      have hn:=List.findSome?_eq_none_iff.mp h s (List.mem_range.mpr (by omega))
      rw [hs] at hn
      contradiction
  | some B =>
    obtain ⟨xs,t,ys,he,ha,_⟩:=List.findSome?_eq_some_iff.mp h
    have ht:t≤s:=by
      have hm:t∈List.range (s+1):=by rw [he];simp
      have :=List.mem_range.mp hm
      omega
    have hm:Event.numeric r j B∈logAt t:=(answered_mem _ _ _ _).mp ha
    have hs:Event.numeric r j B∈logAt s:=actualLog.prefix_mono t s ht _ hm
    exact ((answered_mem _ _ _ _).mpr hs).symm

theorem enum_exact (r s:Nat) : enum r s=true ↔ r≤s := by
  unfold enum logAt
  simp only [decide_eq_true_eq,List.mem_flatMap,List.mem_range,round,List.mem_cons]
  constructor
  · rintro ⟨t,ht,he|he⟩
    · cases he
      omega
    · unfold eventAt at he
      split at he <;> (try split at he) <;> (try split at he) <;> (try split at he) <;> simp_all
  · intro hr
    exact ⟨r,by omega,Or.inl rfl⟩

#print axioms observe_exact
#print axioms answered_mem
#print axioms known_exact
#print axioms enum_exact
end ATG.PaperII.PCMLogOnePrefix
