import PaperIVPackMachine1091
namespace ATG.PaperIVPack1091
open PNP.TM ATG.PaperIVPhysical1090

def blanks (n : Nat) : List Symbol := List.replicate n .blank
def bits (xs : List Bool) : List Symbol := xs.map bitToSymbol

theorem blanks_reverse (n : Nat) : (blanks n).reverse=blanks n := by simp [blanks]
theorem blanks_succ (n : Nat) : blanks (n+1)=.blank::blanks n := by simp [blanks,List.replicate_succ]
theorem blanks_length (n : Nat) : (blanks n).length=n := by simp [blanks]
theorem bits_length (xs : List Bool) : (bits xs).length=xs.length := by simp [bits]

theorem blanks_no_mark (n : Nat) (s : Symbol) (h : s∈blanks n) : s≠.mark := by
  have he : s=.blank := List.eq_of_mem_replicate h
  rw [he]
  decide

theorem bits_no_mark (xs : List Bool) (s : Symbol) (h : s∈bits xs) : s≠.mark := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact bit_ne_mark b

theorem skipX_scan (i : Nat) (L R : List Symbol) :
    steps packMachine (atRight qX L (blanks i++R)) i=atRight qX (blanks i++L) R := by
  have h : ∀ s∈blanks i, packMachine.transition qX s=⟨.running qX,s,.right⟩ := by
    intro s hs
    have he : s=.blank := List.eq_of_mem_replicate hs
    rw [he,tr_X_blank]
    rfl
  simpa [blanks_length,blanks_reverse] using sweep_right packMachine qX (blanks i) L R h

theorem skipY_scan (a : Bool) (i : Nat) (L R : List Symbol) :
    steps packMachine (atRight (qY a) L (blanks i++R)) i=atRight (qY a) (blanks i++L) R := by
  have h : ∀ s∈blanks i, packMachine.transition (qY a) s=⟨.running (qY a),s,.right⟩ := by
    intro s hs
    have he : s=.blank := List.eq_of_mem_replicate hs
    rw [he,tr_Y_blank]
    rfl
  simpa [blanks_length,blanks_reverse] using sweep_right packMachine (qY a) (blanks i) L R h

theorem middle_scan (a : Bool) (xs : List Bool) (L R : List Symbol) :
    steps packMachine (atRight (qMid a) L (bits xs++R)) xs.length =
      atRight (qMid a) ((bits xs).reverse++L) R := by
  have h : ∀ s∈bits xs, packMachine.transition (qMid a) s=⟨.running (qMid a),s,.right⟩ := by
    intro s hs
    rw [tr_mid,scanMark_other _ _ _ _ (bits_no_mark xs s hs)]
    rfl
  simpa [bits_length] using sweep_right packMachine (qMid a) (bits xs) L R h

theorem end_scan (a b : Bool) (ys : List Bool) (L R : List Symbol) :
    steps packMachine (atRight (qEnd a b) L (bits ys++R)) ys.length =
      atRight (qEnd a b) ((bits ys).reverse++L) R := by
  have h : ∀ s∈bits ys, packMachine.transition (qEnd a b) s=⟨.running (qEnd a b),s,.right⟩ := by
    intro s hs
    rw [tr_end,scanMark_other _ _ _ _ (bits_no_mark ys s hs)]
    rfl
  simpa [bits_length] using sweep_right packMachine (qEnd a b) (bits ys) L R h

theorem append_scan (a b : Bool) (o : List Bool) (L : List Symbol) :
    steps packMachine (atRight (qAppend a b) L (bits o)) o.length =
      atRight (qAppend a b) ((bits o).reverse++L) [] := by
  have h : ∀ s∈bits o,packMachine.transition (qAppend a b) s=⟨.running (qAppend a b),s,.right⟩ := by
    intro s hs
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
    exact append_bit a b v
  simpa [bits_length] using sweep_right packMachine (qAppend a b) (bits o) L [] h

theorem append_three (a b : Bool) (L : List Symbol) :
    steps packMachine (atRight (qAppend a b) L []) 3 =
      atLeft qBackOut (bitToSymbol b::bitToSymbol a::L) [.zero] := by
  simp only [steps_succ,steps_zero]
  rw [write_blank_right _ _ _ _ (append_blank a b),
    write_blank_right _ _ _ _ (tr_writeB b),write_blank_left _ _ _ _ tr_writeZ]

theorem backOut_scan (o : List Bool) (L R : List Symbol) :
    steps packMachine (atLeft qBackOut ((bits o).reverse++L) R) o.length =
      atLeft qBackOut L (bits o++R) := by
  have h : ∀ s∈(bits o).reverse, packMachine.transition qBackOut s=⟨.running qBackOut,s,.left⟩ := by
    intro s hs
    rw [List.mem_reverse] at hs
    rw [tr_backOut,scanMark_other _ _ _ _ (bits_no_mark o s hs)]
    rfl
  simpa [bits_length] using sweep_left packMachine qBackOut (bits o).reverse L R h

theorem backY_scan (i : Nat) (ys : List Bool) (L R : List Symbol) :
    steps packMachine (atLeft qBackY ((blanks i++bits ys).reverse++L) R) (i+ys.length) =
      atLeft qBackY L (blanks i++bits ys++R) := by
  have h : ∀ s∈(blanks i++bits ys).reverse,packMachine.transition qBackY s=⟨.running qBackY,s,.left⟩ := by
    intro s hs
    rw [List.mem_reverse,List.mem_append] at hs
    have hn : s≠.mark := hs.elim (blanks_no_mark i s) (bits_no_mark ys s)
    rw [tr_backY,scanMark_other _ _ _ _ hn]
    rfl
  simpa [blanks_length,bits_length,Nat.add_comm] using sweep_left packMachine qBackY (blanks i++bits ys).reverse L R h

theorem backX_scan (i : Nat) (xs : List Bool) (L R : List Symbol) :
    steps packMachine (atLeft qBackX ((blanks i++bits xs).reverse++L) R) (i+xs.length) =
      atLeft qBackX L (blanks i++bits xs++R) := by
  have h : ∀ s∈(blanks i++bits xs).reverse,packMachine.transition qBackX s=⟨.running qBackX,s,.left⟩ := by
    intro s hs
    rw [List.mem_reverse,List.mem_append] at hs
    have hn : s≠.mark := hs.elim (blanks_no_mark i s) (bits_no_mark xs s)
    rw [tr_backX,returnX_other _ hn]
    rfl
  simpa [blanks_length,bits_length,Nat.add_comm] using sweep_left packMachine qBackX (blanks i++bits xs).reverse L R h

theorem check_scan (i : Nat) (L R : List Symbol) :
    steps packMachine (atRight qCheck L (blanks i++R)) i=atRight qCheck (blanks i++L) R := by
  have h : ∀ s∈blanks i, packMachine.transition qCheck s=⟨.running qCheck,s,.right⟩ := by
    intro s hs
    have he : s=.blank := List.eq_of_mem_replicate hs
    rw [he,tr_check_blank]
    rfl
  simpa [blanks_length,blanks_reverse] using sweep_right packMachine qCheck (blanks i) L R h

theorem backX_mark (L R : List Symbol) :
    step packMachine (atLeft qBackX (.mark::L) R)=atRight qStart L (.mark::R) := by
  change step packMachine (atRight qBackX L (.mark::R))=_
  exact stay packMachine _ _ L R _ _ rfl

theorem check_finish (L R : List Symbol) :
    step packMachine (atRight qCheck L (.mark::R))=⟨.halted .accept,tapeAt (.mark::L) R⟩ := by
  cases R <;> rfl

#print axioms blanks_reverse
#print axioms blanks_succ
#print axioms blanks_length
#print axioms bits_length
#print axioms blanks_no_mark
#print axioms bits_no_mark
#print axioms skipX_scan
#print axioms skipY_scan
#print axioms middle_scan
#print axioms end_scan
#print axioms append_scan
#print axioms append_three
#print axioms backOut_scan
#print axioms backY_scan
#print axioms backX_scan
#print axioms check_scan
#print axioms backX_mark
#print axioms check_finish
end ATG.PaperIVPack1091
