import PaperINativeSATInit

/-! The actual initialization and carry witnesses have elapsed times
independent of the chosen tape capacity. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace PaperI.NativeSATUniform
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATTape PaperI.NativeSATCarry PaperI.NativeSATInit
open ATG.PaperII.PCMDecisionCounter
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)
theorem carry_success_uniform (h : Nat) (F : Bits) (pre a b : Bits)
    (hh:h≤F.length+1) (hn:nextBits a=some b) :
    ∃ t,∀ T,iter (step .decision (some nativeCode) F)
      (cfg T 6 h (pre.length+1) (tapeWord T (pre++a))) t=
      cfg T (base 0) 1 0 (tapeWord T (pre++b)) := by
  induction a generalizing pre b with
  | nil=>contradiction
  | cons x rest ih=>
    cases x
    · simp [nextBits] at hn;subst b
      let a' := pre++true::rest
      let t:=1+(pre.length+1)+(h+1)
      refine ⟨t,?_⟩
      intro T
      unfold t
      rw [show 1+(pre.length+1)+(h+1)=1+((pre.length+1)+(h+1)) by omega,iter_add]
      have hstep : iter (step .decision (some nativeCode) F)
          (cfg T 6 h (pre.length+1) (tapeWord T (pre++false::rest))) 1=
          cfg T 2 h pre.length (tapeWord T a') := by simpa [iter,a'] using carry_false T h F pre rest hh
      rw [hstep,iter_add,rewind_finish F T 2 h pre.length a' (Or.inl rfl) hh (by simp [a'])]
      simp only [if_true]
      exact input_reset F T h a' hh
    · cases he:nextBits rest with
      | none=>simp [nextBits,he] at hn
      | some b'=>
        simp [nextBits,he] at hn;subst b
        obtain ⟨t,ht⟩:=ih (pre++[false]) b' he
        refine ⟨1+t,?_⟩
        intro T
        have ht:=ht T
        rw [iter_add]
        have hstep : iter (step .decision (some nativeCode) F)
            (cfg T 6 h (pre.length+1) (tapeWord T (pre++true::rest))) 1=
            cfg T 6 h ((pre++[false]).length+1) (tapeWord T ((pre++[false])++rest)) := by
          simpa [iter,Nat.add_assoc] using carry_true T h F pre rest hh
        rw [hstep,ht]
        simp [List.append_assoc]

theorem carry_failure_uniform (h : Nat) (F : Bits) (pre a : Bits)
    (hh:h≤F.length+1) (hn:nextBits a=none) :
    ∃ t,∀ T, (iter (step .decision (some nativeCode) F)
      (cfg T 6 h (pre.length+1) (tapeWord T (pre++a))) t).state=no := by
  induction a generalizing pre with
  | nil=>
    refine ⟨1,?_⟩
    intro T
    have hc:=carry_end T h F pre hh
    simp only [iter]
    rw [List.append_nil,hc]
    rfl
  | cons x rest ih=>
    cases x
    · simp [nextBits] at hn
    · cases he:nextBits rest with
      | some b=>simp [nextBits,he] at hn
      | none=>
        obtain ⟨t,ht⟩:=ih (pre++[false]) he
        refine ⟨1+t,?_⟩
        intro T
        have ht:=ht T
        rw [iter_add]
        have hstep : iter (step .decision (some nativeCode) F)
            (cfg T 6 h (pre.length+1) (tapeWord T (pre++true::rest))) 1=
            cfg T 6 h ((pre++[false]).length+1) (tapeWord T ((pre++[false])++rest)) := by
          simpa [iter,Nat.add_assoc] using carry_true T h F pre rest hh
        rw [hstep,ht]

theorem init_all_uniform (F : Bits) :
    ∃ t,∀ T,F.length≤T→iter (step .decision (some nativeCode) F) (initial .decision (some nativeCode) T) t=
      cfg T (base 0) 1 0 (tapeWord T (List.replicate F.length false)) := by
  let N:=F.length
  let a:=List.replicate N false
  let t:=1+N+1+(N+1)+(N+2)
  refine ⟨t,?_⟩
  intro T ht
  have hs : iter (step .decision (some nativeCode) F) (initial .decision (some nativeCode) T) 1=
      cfg T 1 1 1 (tapeWord T []) := by simpa [iter] using start_scan F T
  have hscan:=init_scan F T N le_rfl ht
  have he:=tick_raw F T 1 (N+1) (N+1) (tapeWord T a) (by decide) (tape_good _ _ _)
  have hA : (tapeWord T a).getD (N+1) 0=0 := tape_end T a N (by simp [a])
  have hset : (tapeWord T a).set (N+1) 0=tapeWord T a := by rw [←hA,set_same]
  rw [show inputSymbol F (N+1)=3 from input_at_end F,hA] at he
  have hstep : iter (step .decision (some nativeCode) F) (cfg T 1 (N+1) (N+1) (tapeWord T a)) 1=
      cfg T 2 (N+1) N (tapeWord T a) := by
    simpa [iter,actionRaw,moveInput,moveHead,Nat.min_eq_right (show N+1≤F.length+1 by rfl),hset] using he
  have hre:=rewind_finish F T 2 (N+1) N a (Or.inl rfl) (by rfl) (by simp [a])
  have hir:=input_reset F T (N+1) a (by rfl)
  unfold t
  rw [show 1+N+1+(N+1)+(N+2)=1+(N+(1+((N+1)+(N+2)))) by omega,
    iter_add,hs,iter_add,hscan]
  change iter (step .decision (some nativeCode) F) (cfg T 1 (N+1) (N+1) (tapeWord T a))
    (1+(N+1+(N+2)))=_
  rw [iter_add,hstep,iter_add,hre]
  simpa using hir


#print axioms carry_success_uniform
#print axioms carry_failure_uniform
#print axioms init_all_uniform
end PaperI.NativeSATUniform
