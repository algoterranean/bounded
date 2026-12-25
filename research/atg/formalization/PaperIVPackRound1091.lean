import PaperIVPackScans1091
namespace ATG.PaperIVPack1091
open PNP.TM ATG.PaperIVPhysical1090

theorem one_step {n : Nat} (M : TM n) (s : Config n) : steps M s 1=step M s := rfl

def loopTape (L : List Symbol) (i : Nat) (x y o : List Bool) : Config 21 :=
  atRight qStart L (.mark::(blanks i++bits x++ .mark::(blanks i++bits y++ .mark::bits o)))

def forwardClock (i x y o : Nat) := 1+i+1+x+1+i+1+y+1+o+3

/-- Read and erase the next pair of input bits, traverse the literal
separated registers, append one complete triple to the output region. -/
theorem pack_forward (L : List Symbol) (i : Nat) (x y o : List Bool) (a b : Bool) :
    steps packMachine (loopTape L i (a::x) (b::y) o) (forwardClock i x.length y.length o.length) =
      atLeft qBackOut (bitToSymbol b::bitToSymbol a::((bits o).reverse++
        .mark::((blanks (i+1)++bits y).reverse++
        .mark::((blanks (i+1)++bits x).reverse++
        .mark::L)))) [.zero] := by
  unfold loopTape forwardClock
  simp only [bits, List.map_cons,List.append_assoc,List.cons_append,steps_add,one_step]
  rw [step_right packMachine _ _ _ _ _ _ tr_start]
  rw [skipX_scan]
  rw [step_right packMachine _ _ _ _ _ _ (tr_X_bit a)]
  rw [show List.map bitToSymbol x=bits x by rfl]
  rw [middle_scan a x]
  rw [step_right packMachine _ _ _ _ _ _ (by rw [tr_mid,scanMark_mark];rfl)]
  rw [skipY_scan a]
  rw [step_right packMachine _ _ _ _ _ _ (tr_Y_bit a b)]
  rw [show List.map bitToSymbol y=bits y by rfl]
  rw [end_scan a b y]
  rw [step_right packMachine _ _ _ _ _ _ (by rw [tr_end,scanMark_mark];rfl)]
  rw [show List.map bitToSymbol o=bits o by rfl]
  rw [append_scan a b o]
  rw [append_three]
  have hb (j : Nat) (S : List Symbol) : .blank::(blanks j++S)=blanks j++ .blank::S := by
    induction j with
    | zero => rfl
    | succ j ih => simp [blanks_succ,ih]
  simp [blanks_succ,blanks_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,hb]

def backClock (j x y o : Nat) := o+2+1+(j+y)+1+(j+x)+1

theorem pack_backward (L : List Symbol) (j : Nat) (x y o : List Bool) (a b : Bool) :
    steps packMachine
      (atLeft qBackOut (bitToSymbol b::bitToSymbol a::((bits o).reverse++
        .mark::((blanks j++bits y).reverse++
        .mark::((blanks j++bits x).reverse++
        .mark::L)))) [.zero])
      (backClock j x.length y.length o.length) =
      loopTape L j x y (o++[a,b,false]) := by
  let tail := .mark::((blanks j++bits y).reverse++.mark::((blanks j++bits x).reverse++.mark::L))
  have ho := backOut_scan (o++[a,b]) tail [.zero]
  have he : (o++[a,b]).length=o.length+2 := by simp
  rw [he] at ho
  have hh :
      atLeft qBackOut (bitToSymbol b::bitToSymbol a::((bits o).reverse++tail)) [.zero] =
      atLeft qBackOut ((bits (o++[a,b])).reverse++tail) [.zero] := by
    simp [bits,List.reverse_append,List.append_assoc]
  unfold backClock
  rw [show o.length+2+1+(j+y.length)+1+(j+x.length)+1 =
    (o.length+2)+(1+((j+y.length)+(1+((j+x.length)+1)))) by omega]
  change steps packMachine (atLeft qBackOut (bitToSymbol b::bitToSymbol a::((bits o).reverse++tail)) [.zero]) _=_
  rw [steps_add,hh,ho]
  unfold tail
  rw [steps_add,one_step,step_left packMachine _ _ _ _ _ _ (by rw [tr_backOut,scanMark_mark];rfl)]
  rw [steps_add,backY_scan]
  rw [steps_add,one_step,step_left packMachine _ _ _ _ _ _ (by rw [tr_backY,scanMark_mark];rfl)]
  rw [steps_add,backX_scan,one_step,backX_mark]
  simp [loopTape,bits,List.append_assoc,bitToSymbol]

def roundClock (i x y o : Nat) :=
  forwardClock i x y o + backClock (i+1) x y o

theorem roundClock_eq (i x y o : Nat) :
    roundClock i x y o = 4*i+2*x+2*y+2*o+15 := by
  unfold roundClock forwardClock backClock
  omega

theorem pack_round (L : List Symbol) (i : Nat) (x y o : List Bool) (a b : Bool) :
    steps packMachine (loopTape L i (a::x) (b::y) o)
      (roundClock i x.length y.length o.length) =
      loopTape L (i+1) x y (o++[a,b,false]) := by
  rw [roundClock,steps_add,pack_forward,pack_backward]

#print axioms one_step
#print axioms pack_forward
#print axioms pack_backward
#print axioms roundClock_eq
#print axioms pack_round
end ATG.PaperIVPack1091
