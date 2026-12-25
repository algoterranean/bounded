import PaperIVPackChain1091
namespace ATG.PaperIVPack1091
open PNP.TM ATG.PaperIVPhysical1090
open ATG.PaperIVCoordinate1088

/-- Marker-aware reverse reset ends at the packer's literal output-region
boundary, not at an assumed blank or mathematical pointer. -/
def markedResetTransition (q : Fin 6) (s : Symbol) : Transition 6 :=
  if q.val=1 ∧ s=.mark then ⟨.halted .accept,.mark,.right⟩
  else resetTransition q s

def markedReset : TM 6 := ⟨markedResetTransition,resetMachine.start⟩

theorem mark_reset_begin (L : List Symbol) (c : Bool) :
    step markedReset (resetStart L c)=backAt L [.blank] := by
  cases L <;> cases c <;> rfl

theorem mark_reset_row (L R : List Symbol) (a b z : Bool) :
    steps markedReset (backAt (bitToSymbol z::bitToSymbol b::bitToSymbol a::L) R) 3 =
      backAt L (bitToSymbol z::bitToSymbol b::.zero::R) := by
  cases L <;> cases a <;> cases b <;> cases z <;> rfl

theorem mark_reset_finish (L R : List Symbol) :
    step markedReset (backAt (.mark::L) R)=⟨.halted .accept,tapeAt (.mark::L) R⟩ := by
  cases R <;> rfl

theorem mark_reset_rows (rs : List Row) (L R : List Symbol) :
    steps markedReset (backAt ((coded rs).reverse++L) R) (3*rs.length) =
      backAt L (recoded rs++R) := by
  induction rs generalizing L R with
  | nil => simp [coded,recoded]
  | cons r rs ih =>
    simp only [coded,recoded,List.flatMap_cons,List.reverse_append,List.length_cons]
    rw [List.append_assoc,show 3*(rs.length+1)=3*rs.length+3 by omega,steps_add]
    change steps markedReset (steps markedReset
       (backAt ((coded rs).reverse++((codeRow r).reverse++L)) R) (3*rs.length)) 3=_
    rw [ih ((codeRow r).reverse++L) R]
    simp only [codeRow,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
    rw [mark_reset_row]
    simp [newRow,recoded]

theorem mark_reset_exact (rule : ScanRule) (x y : List Bool) (h : x.length=y.length) (c : Bool)
    (L : List Symbol) :
    steps markedReset
      (resetStart ((filledRows rule x y c).reverse++.mark::L) (finalControl rule x y c))
      (3*x.length+2) =
      ⟨.halted .accept,tapeAt (.mark::L) (prepareRows (scanOutput rule x y c) y++[.blank])⟩ := by
  rw [show 3*x.length+2=1+3*x.length+1 by omega,steps_add,steps_add]
  simp only [steps_succ,steps_zero,mark_reset_begin]
  have hr := mark_reset_rows (scanRows rule x y c) (.mark::L) [.blank]
  rw [scanRows_len rule x y c h,coded_scanRows,recoded_scanRows] at hr
  rw [hr,mark_reset_finish]

/-- Actual adder's physical output region contains a left marker from
the packer. The reverse update restores the next operand pair while
preserving that exact marker and every preceding tape cell. -/
theorem packed_add_reset (L : List Symbol) (x y : List Bool) (h : x.length=y.length) :
    let t := (steps (seq packMachine (scanMachine addRule)) (rawPackConfig L x y)
      (7*x.length^2+13*x.length+4)).tape
    steps markedReset ⟨.running markedReset.start,t⟩ (3*x.length+2) =
      ⟨.halted .accept,tapeAt (packedLeft L x.length)
        (prepareRows (addPass x y false).bits y++[.blank])⟩ := by
  dsimp only
  rw [packed_native_add L x y h]
  have hr := mark_reset_exact addRule x y h false
    (blanks x.length++.mark::(blanks x.length++.mark::L))
  rw [addControl_eq,addOutput_eq] at hr
  exact hr

theorem packed_ready_add (L : List Symbol) (x y : List Bool) (h : x.length=y.length) :
    let t := (steps (seq packMachine (scanMachine addRule)) (rawPackConfig L x y)
      (7*x.length^2+13*x.length+4)).tape
    let u := (steps markedReset ⟨.running markedReset.start,t⟩ (3*x.length+2)).tape
    let z := (addPass x y false).bits
    steps (scanMachine addRule) ⟨.running (scanMachine addRule).start,u⟩ (3*x.length+1) =
      finishAt ((filledRows addRule z y false).reverse++packedLeft L x.length)
        (addPass z y false).carry := by
  dsimp only
  rw [packed_add_reset L x y h]
  obtain ⟨hz,_,_⟩ := addPass_exact x y false h
  have hp := physical_scan_sentinel addRule (addPass x y false).bits y (packedLeft L x.length) false (hz.trans h)
  rw [hz,addControl_eq] at hp
  exact hp

#print axioms mark_reset_begin
#print axioms mark_reset_row
#print axioms mark_reset_finish
#print axioms mark_reset_rows
#print axioms mark_reset_exact
#print axioms packed_add_reset
#print axioms packed_ready_add
end ATG.PaperIVPack1091
