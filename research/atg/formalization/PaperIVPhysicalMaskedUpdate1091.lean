import PaperIVPhysicalMasked1091
import PaperIVPhysicalReset1090
namespace ATG.PaperIVPhysical1091
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVCoordinate1088 ATG.BinaryPVCut

theorem mask_final (b : Bool) (x y : List Bool) (h:x.length=y.length) :
    maskedSumRun b x y =
      selectedConf b (finishAt ((filledRows (selectedRule b) x y false).reverse++[.blank])
        (finalControl (selectedRule b) x y false)) := by
  unfold maskedSumRun
  rw [show 3*x.length+2=1+(3*x.length+1) by omega,
    steps_add maskMachine _ 1 (3*x.length+1)]
  change steps maskMachine (step maskMachine (initConfig maskMachine (b::prepareBits x y))) (3*x.length+1)=_
  rw [mask_initial,mask_steps_match,physical_scan _ x y _ false h]

theorem mask_running (b : Bool) (x y : List Bool) (h:x.length=y.length)
    (i : Nat) (hi:i≤3*x.length+1) :
    ∃ q,(steps maskMachine (initConfig maskMachine (b::prepareBits x y)) i).state=.running q := by
  apply running_prefix_before _ _ (3*x.length+1) i hi
  rw [show 3*x.length+1=1+3*x.length by omega,steps_add maskMachine _ 1 (3*x.length)]
  change ∃ q, (steps maskMachine (step maskMachine (initConfig maskMachine (b::prepareBits x y))) (3*x.length)).state=.running q
  rw [mask_initial,mask_steps_match]
  have hp := physical_prefix (selectedRule b) x y [.blank] [] false h
  rw [List.append_nil] at hp
  rw [hp]
  exact ⟨selectedFin b (q0 (finalControl (selectedRule b) x y false)),rfl⟩

theorem reset_explicit_blank (rule : ScanRule) (x y : List Bool) (h : x.length=y.length) (c : Bool) :
    steps resetMachine (resetStart ((filledRows rule x y c).reverse++[.blank]) (finalControl rule x y c))
      (3*x.length+2) =
      ⟨.halted .accept,tapeAt [.blank] (prepareRows (scanOutput rule x y c) y++[.blank])⟩ := by
  rw [show 3*x.length+2=1+3*x.length+1 by omega,
    steps_add resetMachine _ (1+3*x.length) 1,steps_add resetMachine _ 1 (3*x.length)]
  simp only [steps_succ,steps_zero,reset_begin]
  have hr := reset_rows (scanRows rule x y c) [.blank] [.blank]
  rw [scanRows_len rule x y c h,coded_scanRows,recoded_scanRows] at hr
  rw [hr]
  cases hR:prepareRows (scanOutput rule x y c) y++[.blank] <;> rfl


def updateMachine : TM 27 := seq maskMachine resetMachine

/-- Combined actual forward conditional-add and reverse in-place
accumulator update; the consumed mask is its physical blank boundary.
The exact post-tape contains the updated accumulator and preserved
weight cells, prepared for another pass with no hidden copy. -/
theorem native_masked_update (b : Bool) (x y : List Bool) (h:x.length=y.length) :
    steps updateMachine (initConfig updateMachine (b::prepareBits x y)) (6*x.length+4)=
      ⟨.halted .accept,tapeAt [.blank]
        (prepareRows (if b then (addPass x y false).bits else x) y++[.blank])⟩ := by
  let mid := (finishAt ((filledRows (selectedRule b) x y false).reverse++[.blank])
        (finalControl (selectedRule b) x y false)).tape
  let fin := tapeAt [.blank] (prepareRows (scanOutput (selectedRule b) x y false) y++[.blank])
  have hm : steps maskMachine (initConfig maskMachine (b::prepareBits x y)) (3*x.length+1+1)=
      ⟨.halted .accept,mid⟩ := mask_final b x y h
  have hr : steps resetMachine ⟨.running resetMachine.start,mid⟩ (3*x.length+2)=
      ⟨.halted .accept,fin⟩ := reset_explicit_blank (selectedRule b) x y h false
  have he := steps_seq_chain_tape' maskMachine resetMachine
    (initTape (b::prepareBits x y)) mid fin (3*x.length+1) (3*x.length+2)
    (mask_running b x y h) (congrArg Config.state hm) (congrArg Config.tape hm)
    (congrArg Config.state hr) (congrArg Config.tape hr)
  change steps updateMachine (initConfig updateMachine (b::prepareBits x y)) _ = _ at he
  rw [show 6*x.length+4=3*x.length+1+1+(3*x.length+2) by omega,he]
  dsimp only [fin]
  cases b
  · rw [skip_output _ _ h]
    rfl
  · change (⟨.halted .accept,tapeAt [.blank] (prepareRows (scanOutput addRule x y false) y++[.blank])⟩ : Config 27)=_
    rw [addOutput_eq]
    rfl

#print axioms mask_final
#print axioms mask_running
#print axioms reset_explicit_blank
#print axioms native_masked_update
end ATG.PaperIVPhysical1091
