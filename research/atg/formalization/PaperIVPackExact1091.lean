import PaperIVPackRound1091
namespace ATG.PaperIVPack1091
open PNP.TM ATG.PaperIVPhysical1090

def roundsClock : Nat → List Bool → List Bool → List Bool → Nat
  | i,a::x,b::y,o =>
    roundClock i x.length y.length o.length + roundsClock (i+1) x y (o++[a,b,false])
  | _,_,_,_ => 0

theorem rounds_clock_closed (i : Nat) (x y o : List Bool) (h:x.length=y.length) :
    roundsClock i x y o=x.length*(4*i+7*x.length+2*o.length+8) := by
  induction x generalizing y i o with
  | nil => cases y <;> simp [roundsClock]
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have he : xs.length=ys.length := by simpa using h
      simp only [roundsClock,roundClock_eq,List.length_cons]
      rw [ih (i+1) ys (o++[a,b,false]) he,← he]
      simp
      ring

theorem pack_rounds (L : List Symbol) (i : Nat) (x y o : List Bool) (h:x.length=y.length) :
    steps packMachine (loopTape L i x y o) (roundsClock i x y o)=
      loopTape L (i+x.length) [] [] (o++prepareBits x y) := by
  induction x generalizing y i o with
  | nil =>
    cases y with
    | nil => simp [roundsClock,prepareBits]
    | cons => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have he : xs.length=ys.length := by simpa using h
      simp only [roundsClock,steps_add,prepareBits,List.length_cons]
      rw [pack_round,ih (i+1) ys (o++[a,b,false]) he]
      congr 1
      · omega
      · simp [List.append_assoc]

def packedLeft (L : List Symbol) (i : Nat) : List Symbol :=
  .mark::(blanks i++ .mark::(blanks i++.mark::L))

theorem finish_prefix (L : List Symbol) (i : Nat) (o : List Bool) :
    steps packMachine (loopTape L i [] [] o) (2*i+2)=
      atRight qCheck (blanks i++.mark::(blanks i++.mark::L)) (.mark::bits o) := by
  have hclock : 2*i+2=1+i+1+i := by omega
  rw [hclock]
  unfold loopTape
  simp only [bits,List.map_nil,List.nil_append,List.append_assoc,List.cons_append,steps_add,one_step]
  rw [step_right packMachine _ _ _ _ _ _ tr_start,skipX_scan,
      step_right packMachine _ _ _ _ _ _ tr_X_end,check_scan]

theorem pack_finish (L : List Symbol) (i : Nat) (o : List Bool) :
    steps packMachine (loopTape L i [] [] o) (2*i+3)=
      ⟨.halted .accept,tapeAt (packedLeft L i) (bits o)⟩ := by
  rw [show 2*i+3=(2*i+2)+1 by omega,steps_add,one_step,finish_prefix,check_finish]
  rfl

/-- This is an actual PNP machine computation starting from two
marker-delimited binary blocks, not an abstract rearrangement.
It produces a new contiguous prepared interleaved register region
and parks at its first cell. The consumed source blocks remain
blank, with physical delimiters retained to the left. -/
theorem pack_exact (x y : List Bool) (L : List Symbol) (h : x.length=y.length) :
    steps packMachine (loopTape L 0 x y []) (7*x.length^2+10*x.length+3) =
      ⟨.halted .accept,tapeAt (packedLeft L x.length) (prepareRows x y)⟩ := by
  have hc := rounds_clock_closed 0 x y [] h
  rw [show 7*x.length^2+10*x.length+3=
      roundsClock 0 x y []+(2*x.length+3) by rw [hc]; simp; ring,steps_add]
  rw [pack_rounds L 0 x y [] h]
  simp only [Nat.zero_add,List.nil_append]
  rw [pack_finish]
  rw [show bits (prepareBits x y)=prepareRows x y from prepareBits_map x y]

theorem pack_running_before (x y : List Bool) (L : List Symbol) (h:x.length=y.length)
    (j : Nat) (hj : j≤7*x.length^2+10*x.length+2) :
    ∃ q,(steps packMachine (loopTape L 0 x y []) j).state=.running q := by
  apply running_prefix_before _ _ _ _ hj
  have hc := rounds_clock_closed 0 x y [] h
  rw [show 7*x.length^2+10*x.length+2=
      roundsClock 0 x y []+(2*x.length+2) by rw [hc]; simp; ring,steps_add]
  rw [pack_rounds L 0 x y [] h]
  simp only [Nat.zero_add,List.nil_append]
  rw [finish_prefix]
  exact ⟨qCheck,rfl⟩

theorem pack_clock_bound (x y : List Bool) :
    7*x.length^2+10*x.length+3 ≤ 7*(x.length+y.length+3)^2+10*(x.length+y.length+3)+3 := by
  have h : x.length≤x.length+y.length+3 := by omega
  have hp := Nat.pow_le_pow_left h 2
  omega

#print axioms rounds_clock_closed
#print axioms pack_rounds
#print axioms finish_prefix
#print axioms pack_finish
#print axioms pack_exact
#print axioms pack_running_before
#print axioms pack_clock_bound
end ATG.PaperIVPack1091
