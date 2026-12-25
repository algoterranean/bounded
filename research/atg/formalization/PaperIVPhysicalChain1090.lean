import PaperIVPhysicalReset1090
namespace ATG.PaperIVPhysical1090
open PNP.TM
open ATG.PaperIVCoordinate1088 ATG.BinaryPVCut

/-- Result-to-input update is the composition of two actual PNP
machines, with no mathematical tape copy at the handoff. -/
theorem physical_update (rule : ScanRule) (x y : List Bool) (h : x.length=y.length) :
    steps (seq (scanMachine rule) resetMachine)
      (initConfig (seq (scanMachine rule) resetMachine) (prepareBits x y)) (6*x.length+3) =
      ⟨.halted .accept,tapeAt [.blank]
       (prepareRows (scanOutput rule x y false) y++[.blank])⟩ := by
  rw [show 6*x.length+3=3*x.length+1+(3*x.length+2) by omega]
  rw [native_scan_seq rule resetMachine x y h]
  have hr := reset_exact rule x y h false
  simp only [List.append_nil]
  change (⟨liftStateRight 10 (steps resetMachine
    (resetStart (filledRows rule x y false).reverse (finalControl rule x y false))
    (3*x.length+2)).state,
    (steps resetMachine
    (resetStart (filledRows rule x y false).reverse (finalControl rule x y false))
    (3*x.length+2)).tape⟩ : Config (10+6))=_
  rw [hr]
  rfl

/-- With explicit trailing sentinel and an arbitrary already existing
left tape side the next forward pass still executes the exact row scan;
no absent-vs-present-blank equality is assumed in the proof. -/
theorem physical_scan_sentinel (rule : ScanRule) (x y : List Bool) (L : List Symbol)
    (c : Bool) (h : x.length=y.length) :
    steps (scanMachine rule) (startAt L (prepareRows x y++[.blank]) c) (3*x.length+1) =
      finishAt ((filledRows rule x y c).reverse++L) (finalControl rule x y c) := by
  rw [steps_succ,physical_prefix rule x y L [.blank] c h]
  change step (scanMachine rule)
    (startAt ((filledRows rule x y c).reverse++L) [] (finalControl rule x y c))=_
  exact step_finish _ _ _

/-- Physically produced tape is already a valid prepared input for the
next scan, retaining its additional explicit boundary cells. The reset
sweep discards the previous carry (a modular register update). -/
theorem physical_add_update (x y : List Bool) (h : x.length=y.length) :
    steps (seq (scanMachine addRule) resetMachine)
      (initConfig (seq (scanMachine addRule) resetMachine) (prepareBits x y)) (6*x.length+3) =
      ⟨.halted .accept,tapeAt [.blank]
       (prepareRows (addPass x y false).bits y++[.blank])⟩ := by
  rw [physical_update addRule x y h,addOutput_eq]

theorem ready_next_add (x y : List Bool) (h : x.length=y.length) :
    let t := (steps (seq (scanMachine addRule) resetMachine)
      (initConfig (seq (scanMachine addRule) resetMachine) (prepareBits x y)) (6*x.length+3)).tape
    let z := (addPass x y false).bits
    let c := steps (scanMachine addRule) ⟨.running (scanMachine addRule).start,t⟩ (3*x.length+1)
    c.state=.halted .accept ∧ outputBits (c.tape.left.reverse.drop 1)=(addPass z y false).bits ∧
      c.tape.head=bitToSymbol (addPass z y false).carry := by
  dsimp only
  rw [physical_add_update x y h]
  obtain ⟨hz,_,_⟩ := addPass_exact x y false h
  have he : (addPass x y false).bits.length=y.length := hz.trans h
  have hh := physical_scan_sentinel addRule (addPass x y false).bits y [.blank] false he
  rw [hz] at hh
  have heq : steps (scanMachine addRule)
      ⟨.running (scanMachine addRule).start,tapeAt [.blank] (prepareRows (addPass x y false).bits y++[.blank])⟩
      (3*x.length+1)=finishAt ((filledRows addRule (addPass x y false).bits y false).reverse++[.blank])
        (finalControl addRule (addPass x y false).bits y false) := hh
  rw [heq]
  simp [finishAt,outputBits_filled,addOutput_eq,addControl_eq]

#print axioms physical_update
#print axioms physical_scan_sentinel
#print axioms physical_add_update
#print axioms ready_next_add
end ATG.PaperIVPhysical1090
