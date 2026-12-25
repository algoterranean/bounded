import PaperIVPackExact1091
namespace ATG.PaperIVPack1091
open PNP.TM ATG.PaperIVPhysical1090
open ATG.PaperIVCoordinate1088 ATG.BinaryPVCut

def rawPackConfig {m : Nat} (L : List Symbol) (x y : List Bool) : Config (21+m) :=
  let s:=loopTape L 0 x y []
  ⟨liftStateLeft m s.state,s.tape⟩

theorem check_redirect {m : Nat} (M : TM m) (L R : List Symbol) :
    step (seq packMachine M)
      ⟨.running (liftFinLeft m qCheck),tapeAt L (.mark::R)⟩ =
      ⟨.running (liftFinRight 21 M.start),tapeAt (.mark::L) R⟩ := by
  rw [step_seq_redirect]
  · cases R <;> rfl
  · rfl

/-- Direct physical packer to arbitrary next PNP machine. No abstract
conversion or latent copying of registers at the stage boundary. -/
theorem native_pack_seq {m : Nat} (M : TM m) (L : List Symbol) (x y : List Bool)
    (h : x.length=y.length) (k : Nat) :
    let next := steps M ⟨.running M.start,tapeAt (packedLeft L x.length) (prepareRows x y)⟩ k
    steps (seq packMachine M) (rawPackConfig L x y) (7*x.length^2+10*x.length+3+k) =
      ⟨liftStateRight 21 next.state,next.tape⟩ := by
  dsimp only
  have hrun (i : Nat) (hi : i≤7*x.length^2+10*x.length+2) :=
    pack_running_before x y L h i hi
  have hm := steps_seq_left_match packMachine M (loopTape L 0 x y _)
      (7*x.length^2+10*x.length+2) hrun
  have hc := rounds_clock_closed 0 x y [] h
  have hp : steps packMachine (loopTape L 0 x y []) (7*x.length^2+10*x.length+2)=
      atRight qCheck (blanks x.length++.mark::(blanks x.length++.mark::L))
        (.mark::prepareRows x y) := by
    rw [show 7*x.length^2+10*x.length+2=
        roundsClock 0 x y []+(2*x.length+2) by rw [hc]; simp; ring,steps_add]
    rw [pack_rounds L 0 x y [] h]
    simp only [Nat.zero_add,List.nil_append]
    rw [finish_prefix]
    rw [show bits (prepareBits x y)=prepareRows x y from prepareBits_map x y]
  rw [hp] at hm
  unfold rawPackConfig
  rw [show 7*x.length^2+10*x.length+3+k= (7*x.length^2+10*x.length+2)+1+k by omega]
  rw [steps_add,steps_succ,hm]
  change steps (seq packMachine M)
    (step (seq packMachine M) ⟨.running (liftFinLeft m qCheck), tapeAt
      (blanks x.length++.mark::(blanks x.length++.mark::L)) (.mark::prepareRows x y)⟩) k=_
  rw [check_redirect]
  exact steps_seq_right_match packMachine M
    ⟨.running M.start,tapeAt (packedLeft L x.length) (prepareRows x y)⟩ k

/-- Literal separated raw register tape -> actual packer -> actual
adder, with exactly quadratic physical transition count. -/
theorem packed_native_add (L : List Symbol) (x y : List Bool) (h:x.length=y.length) :
    steps (seq packMachine (scanMachine addRule)) (rawPackConfig L x y)
      (7*x.length^2+13*x.length+4) =
      ⟨.halted .accept,
        (finishAt ((filledRows addRule x y false).reverse++packedLeft L x.length)
          (addPass x y false).carry).tape⟩ := by
  rw [show 7*x.length^2+13*x.length+4=(7*x.length^2+10*x.length+3)+(3*x.length+1) by omega]
  rw [native_pack_seq (scanMachine addRule) L x y h]
  have hp := physical_scan addRule x y (packedLeft L x.length) false h
  have he : steps (scanMachine addRule)
      ⟨.running (scanMachine addRule).start,tapeAt (packedLeft L x.length) (prepareRows x y)⟩
      (3*x.length+1)=_ := hp
  rw [he,addControl_eq]
  rfl

theorem packed_native_compare (L : List Symbol) (x y : List Bool) (h:x.length=y.length) :
    (steps (seq packMachine (scanMachine compareRule)) (rawPackConfig L x y)
      (7*x.length^2+13*x.length+4)).tape.head=.one ↔ decodeBits x<decodeBits y := by
  rw [show 7*x.length^2+13*x.length+4=(7*x.length^2+10*x.length+3)+(3*x.length+1) by omega]
  rw [native_pack_seq (scanMachine compareRule) L x y h]
  have hp := physical_scan compareRule x y (packedLeft L x.length) false h
  have he : steps (scanMachine compareRule)
      ⟨.running (scanMachine compareRule).start,tapeAt (packedLeft L x.length) (prepareRows x y)⟩
      (3*x.length+1)=_ := hp
  rw [he,compareControl_eq]
  obtain ⟨_,hv⟩ := comparePass_exact x y false h
  cases hh : (comparePass x y false).less <;> simp [finishAt,hh,bitToSymbol] at hv ⊢ <;> exact hv

#print axioms check_redirect
#print axioms native_pack_seq
#print axioms packed_native_add
#print axioms packed_native_compare
end ATG.PaperIVPack1091
