import PaperINativeSATTape

/-! Actual native little-endian increment. A false bit changes to true
and the assignment/input are rewound; successive true bits are cleared
until the first false bit, or the end blank forces the actual NO state. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace PaperI.NativeSATCarry
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATTape ATG.PaperII.PCMDecisionCounter
open ATG.PaperII.PCMCutoff (iter iter_add)
open ATG.PaperII.PCMRight (set_same)

theorem tape_read_append (T : Nat) (pre rest : Bits) (b : Bool) :
    (tapeWord T (pre++b::rest)).getD (pre.length+1) 0=digit b := by
  rw [tape_bit _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem tape_set_append (T : Nat) (pre rest : Bits) (b c : Bool) :
    (tapeWord T (pre++b::rest)).set (pre.length+1) (digit c)=
      tapeWord T (pre++c::rest) := by
  unfold tapeWord
  simp only [List.map_append,List.map_cons,List.length_append,List.length_cons,List.set_cons_succ]
  rw [List.append_assoc,List.append_assoc]
  simp only [List.cons_append]
  rw [List.set_append_right _ _ (by simp),List.length_map,Nat.sub_self,List.set_cons_zero]

theorem carry_true (T h : Nat) (F : Bits) (pre rest : Bits) (hh:h≤F.length+1) :
    step .decision (some nativeCode) F (cfg T 6 h (pre.length+1) (tapeWord T (pre++true::rest))) =
      cfg T 6 h (pre.length+2) (tapeWord T ((pre++[false])++rest)) := by
  have he := tick_raw F T 6 h (pre.length+1) (tapeWord T (pre++true::rest)) (by decide) (tape_good _ _ _)
  rw [tape_read_append] at he
  have hs := tape_set_append T pre rest true false
  change (tapeWord T (pre++true::rest)).set (pre.length+1) 1 = _ at hs
  simpa [actionRaw,digit,bitNat,moveInput,moveHead,Nat.min_eq_right hh,
    hs,List.append_assoc,Nat.add_assoc] using he

theorem carry_false (T h : Nat) (F : Bits) (pre rest : Bits) (hh:h≤F.length+1) :
    step .decision (some nativeCode) F (cfg T 6 h (pre.length+1) (tapeWord T (pre++false::rest))) =
      cfg T 2 h pre.length (tapeWord T (pre++true::rest)) := by
  have he := tick_raw F T 6 h (pre.length+1) (tapeWord T (pre++false::rest)) (by decide) (tape_good _ _ _)
  rw [tape_read_append] at he
  have hs := tape_set_append T pre rest false true
  change (tapeWord T (pre++false::rest)).set (pre.length+1) 2 = _ at hs
  simpa [actionRaw,digit,bitNat,moveInput,moveHead,Nat.min_eq_right hh,hs] using he

theorem carry_end (T h : Nat) (F : Bits) (pre : Bits) (hh:h≤F.length+1) :
    step .decision (some nativeCode) F (cfg T 6 h (pre.length+1) (tapeWord T pre)) =
      cfg T no h (pre.length+1) (tapeWord T pre) := by
  have he := tick_raw F T 6 h (pre.length+1) (tapeWord T pre) (by decide) (tape_good _ _ _)
  have hz:=tape_end T pre pre.length le_rfl
  rw [hz] at he
  have hs : (tapeWord T pre).set (pre.length+1) 0=tapeWord T pre := by rw [←hz,set_same]
  simpa [actionRaw,hold,moveInput,moveHead,Nat.min_eq_right hh,hs] using he

def nextBits : Bits→Option Bits
  | []=>none
  | false::rest=>some (true::rest)
  | true::rest=>(nextBits rest).map (false::·)

theorem nextBits_length {a b : Bits} (h:nextBits a=some b) : b.length=a.length := by
  induction a generalizing b with
  | nil=>contradiction
  | cons x rest ih=>
    cases x
    · simp [nextBits] at h; subst b;rfl
    · cases he:nextBits rest with
      | none=>simp [nextBits,he] at h
      | some r=>simp [nextBits,he] at h;subst b;simp [ih he]

/-- Running the actual carry phase, then physical rewind and actual
input reset, starts precisely the next assignment trial. -/
theorem carry_success (T h : Nat) (F : Bits) (pre a b : Bits)
    (hh:h≤F.length+1) (hn:nextBits a=some b) :
    ∃ t,iter (step .decision (some nativeCode) F)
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
        rw [iter_add]
        have hstep : iter (step .decision (some nativeCode) F)
            (cfg T 6 h (pre.length+1) (tapeWord T (pre++true::rest))) 1=
            cfg T 6 h ((pre++[false]).length+1) (tapeWord T ((pre++[false])++rest)) := by
          simpa [iter,Nat.add_assoc] using carry_true T h F pre rest hh
        rw [hstep,ht]
        simp [List.append_assoc]

theorem carry_failure (T h : Nat) (F : Bits) (pre a : Bits)
    (hh:h≤F.length+1) (hn:nextBits a=none) :
    ∃ t k B,iter (step .decision (some nativeCode) F)
      (cfg T 6 h (pre.length+1) (tapeWord T (pre++a))) t=cfg T no h k B := by
  induction a generalizing pre with
  | nil=>
    refine ⟨1,pre.length+1,tapeWord T pre,?_⟩
    simpa [iter] using carry_end T h F pre hh
  | cons x rest ih=>
    cases x
    · simp [nextBits] at hn
    · cases he:nextBits rest with
      | some b=>simp [nextBits,he] at hn
      | none=>
        obtain ⟨t,k,B,ht⟩:=ih (pre++[false]) he
        refine ⟨1+t,k,B,?_⟩
        rw [iter_add]
        have hstep : iter (step .decision (some nativeCode) F)
            (cfg T 6 h (pre.length+1) (tapeWord T (pre++true::rest))) 1=
            cfg T 6 h ((pre++[false]).length+1) (tapeWord T ((pre++[false])++rest)) := by
          simpa [iter,Nat.add_assoc] using carry_true T h F pre rest hh
        rw [hstep,ht]

#print axioms tape_read_append
#print axioms tape_set_append
#print axioms carry_true
#print axioms carry_false
#print axioms carry_end
#print axioms nextBits_length
#print axioms carry_success
#print axioms carry_failure
end PaperI.NativeSATCarry
