import PaperINativeSATToken

/-! Actual binary assignment tape, safe rewinds, input reset, and
little-endian carry. Physical work symbol 0 is blank, 1 is false,
2 is true. Position zero is an invariant blank origin. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace PaperI.NativeSATTape
open PaperI.Native PaperI.NativeSATCode ATG.PaperII.PCMDecisionCounter
open ATG.PaperII.PCMCutoff (iter iter_add)
open ATG.PaperII.PCMRight (set_same)

def digit (b : Bool) : Nat := bitNat b+1
def tapeWord (T : Nat) (a : Bits) : List Nat :=
  0::(a.map digit ++ List.replicate (T-a.length) 0)

theorem tape_origin (T : Nat) (a : Bits) : (tapeWord T a).getD 0 0=0 := rfl

theorem tape_bit (T : Nat) (a : Bits) (j : Nat) (hj:j<a.length) :
    (tapeWord T a).getD (j+1) 0=digit (a.getD j false) := by
  unfold tapeWord
  simp only [List.getD_cons_succ]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hj),List.getElem?_map,
    List.getElem?_eq_getElem hj,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  rfl

theorem tape_end (T : Nat) (a : Bits) (j : Nat) (hj:a.length≤j) :
    (tapeWord T a).getD (j+1) 0=0 := by
  unfold tapeWord
  simp only [List.getD_cons_succ,List.getD_eq_getElem?_getD,List.getElem?_cons_succ]
  have hmap : (a.map digit).length≤j := by simpa using hj
  rw [List.getElem?_append_right hmap,List.length_map]
  by_cases h:j-a.length<T-a.length
  · simp [List.getElem?_replicate, h]
  · simp [List.getElem?_replicate, h]

theorem tape_positive (T : Nat) (a : Bits) (k : Nat) (hk:0<k) (hka:k≤a.length) :
    0<(tapeWord T a).getD k 0 := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [tape_bit T a j (by omega)]
  unfold digit
  omega

theorem tape_good (T : Nat) (a : Bits) (k : Nat) :
    (tapeWord T a).getD k 0<3 := by
  cases k with
  | zero=>rw [tape_origin];decide
  | succ j=>
    by_cases hj:j<a.length
    · rw [tape_bit _ _ _ hj];cases a.getD j false <;> decide
    · rw [tape_end _ _ _ (by omega)];decide

theorem input_nonzero (F : Bits) (h : Nat) (hh:0<h) : inputSymbol F h≠0 := by
  unfold inputSymbol
  simp [show h≠0 by omega]
  split <;> omega

theorem input_at_end (F : Bits) : inputSymbol F (F.length+1)=3 := by
  simp [inputSymbol,show ¬F.length+1=0 by omega,show ¬F.length+1≤F.length by omega]

theorem step_rewind (F : Bits) (T s h k : Nat) (a : Bits)
    (hs:s=2 ∨ s=7 ∨ s=8) (hh:h≤F.length+1) (hk:0<k) (hka:k≤a.length) :
    step .decision (some nativeCode) F (cfg T s h k (tapeWord T a)) =
      cfg T s h (k-1) (tapeWord T a) := by
  have hsl:s<Q := by unfold Q;omega
  have he:=tick_raw F T s h k (tapeWord T a) hsl (tape_good T a k)
  have hp:=tape_positive T a k hk hka
  have hn : (tapeWord T a).getD k 0≠0 := by omega
  have hn' : (tapeWord T a)[k]?.getD 0≠0 := by simpa only [List.getD_eq_getElem?_getD] using hn
  rcases hs with rfl|rfl|rfl <;>
    simpa [actionRaw,hn,hn',moveInput,moveHead,Nat.min_eq_right hh,set_same] using he

theorem rewind_to_origin (F : Bits) (T s h k : Nat) (a : Bits)
    (hs:s=2 ∨ s=7 ∨ s=8) (hh:h≤F.length+1) (hka:k≤a.length) :
    iter (step .decision (some nativeCode) F) (cfg T s h k (tapeWord T a)) k =
      cfg T s h 0 (tapeWord T a) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [show k+1=1+k by omega,iter_add]
    have he : iter (step .decision (some nativeCode) F) (cfg T s h (k+1) (tapeWord T a)) 1=
        cfg T s h k (tapeWord T a) := by
      simpa [iter] using step_rewind F T s h (k+1) a hs hh (by omega) hka
    rw [Nat.add_comm 1 k,he];exact ih (by omega)

theorem rewind_finish (F : Bits) (T s h k : Nat) (a : Bits)
    (hs:s=2 ∨ s=7 ∨ s=8) (hh:h≤F.length+1) (hka:k≤a.length) :
    iter (step .decision (some nativeCode) F) (cfg T s h k (tapeWord T a)) (k+1) =
      cfg T (if s=2 then 3 else base (s-5)) h 0 (tapeWord T a) := by
  rw [iter_add,rewind_to_origin F T s h k a hs hh hka]
  have hsl:s<Q := by unfold Q;omega
  have he:=tick_raw F T s h 0 (tapeWord T a) hsl (tape_good T a 0)
  rcases hs with rfl|rfl|rfl <;>
    simpa [iter,actionRaw,tape_origin,hold,moveInput,moveHead,Nat.min_eq_right hh,set_same,tapeWord] using he

theorem input_reset_step (F : Bits) (T h : Nat) (a : Bits)
    (hh:0<h) (hF:h≤F.length+1) :
    step .decision (some nativeCode) F (cfg T 3 h 0 (tapeWord T a)) =
      cfg T 3 (h-1) 0 (tapeWord T a) := by
  have he:=tick_raw F T 3 h 0 (tapeWord T a) (by decide) (tape_good T a 0)
  have hn:=input_nonzero F h hh
  simpa [actionRaw,hn,tape_origin,hold,moveInput,moveHead,Nat.min_eq_right (show h-1≤F.length+1 by omega),set_same,tapeWord] using he

theorem input_reset (F : Bits) (T h : Nat) (a : Bits) (hF:h≤F.length+1) :
    iter (step .decision (some nativeCode) F) (cfg T 3 h 0 (tapeWord T a)) (h+1) =
      cfg T (base 0) 1 0 (tapeWord T a) := by
  induction h with
  | zero=>
    have he:=tick_raw F T 3 0 0 (tapeWord T a) (by decide) (tape_good T a 0)
    simpa [iter,actionRaw,inputSymbol,hold,tape_origin,moveInput,moveHead,set_same,tapeWord] using he
  | succ h ih=>
    rw [show (h+1)+1=1+(h+1) by omega,iter_add]
    have he : iter (step .decision (some nativeCode) F) (cfg T 3 (h+1) 0 (tapeWord T a)) 1=
        cfg T 3 h 0 (tapeWord T a) := by simpa [iter] using input_reset_step F T (h+1) a (by omega) hF
    rw [he];exact ih (by omega)

#print axioms tape_origin
#print axioms tape_bit
#print axioms tape_end
#print axioms tape_positive
#print axioms tape_good
#print axioms input_nonzero
#print axioms input_at_end
#print axioms step_rewind
#print axioms rewind_to_origin
#print axioms rewind_finish
#print axioms input_reset_step
#print axioms input_reset
end PaperI.NativeSATTape
