import PaperIVPhysicalArithmetic1090
import PaperIVCoordinateAccum1088

namespace ATG.PaperIVPhysical1091
open PNP.TM ATG.PaperIVPhysical1090
open ATG.PaperIVCoordinate1088 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut

def selectedRule (b : Bool) : ScanRule :=
  if b then addRule else ⟨fun _ _ _ => false,fun a _ _ => a⟩

def selectedFin (b : Bool) (q : Fin 10) : Fin 21 :=
  ⟨if b then 11+q.val else 1+q.val,by split <;> omega⟩

def selectedState (b : Bool) : MachineState 10 → MachineState 21
  | .running q => .running (selectedFin b q)
  | .halted h => .halted h

def selectedTransition (b : Bool) (t : Transition 10) : Transition 21 :=
  ⟨selectedState b t.nextState,t.write,t.move⟩

def maskTransition (q : Fin 21) (s : Symbol) : Transition 21 :=
  if h:q.val=0 then
    match s with
    | .zero => ⟨.running (selectedFin false (q0 false)),.blank,.right⟩
    | .one => ⟨.running (selectedFin true (q0 false)),.blank,.right⟩
    | _ => ⟨.halted .reject,s,.stay⟩
  else if hq:q.val<11 then
    selectedTransition false ((scanMachine (selectedRule false)).transition ⟨q.val-1,by omega⟩ s)
  else selectedTransition true ((scanMachine (selectedRule true)).transition ⟨q.val-11,by omega⟩ s)

def maskMachine : TM 21 := ⟨maskTransition,0⟩

def selectedConf (b : Bool) (C : Config 10) : Config 21 :=
  ⟨selectedState b C.state,C.tape⟩

theorem mask_transition_match (b : Bool) (q : Fin 10) (s : Symbol) :
    maskMachine.transition (selectedFin b q) s =
      selectedTransition b ((scanMachine (selectedRule b)).transition q s) := by
  cases b
  · change maskTransition _ _=_
    have h0 : ¬1+q.val=0 := by omega
    have h1 : 1+q.val<11 := by omega
    simp [maskTransition,selectedFin,h0,h1]
  · change maskTransition _ _=_
    have h0 : ¬11+q.val=0 := by omega
    have h1 : ¬11+q.val<11 := by omega
    simp [maskTransition,selectedFin,h0,h1]

theorem mask_step_match (b : Bool) (C : Config 10) :
    step maskMachine (selectedConf b C)=selectedConf b (step (scanMachine (selectedRule b)) C) := by
  cases C with
  | mk st tape =>
    cases st with
    | halted h => rfl
    | running q =>
      change (step maskMachine ⟨.running (selectedFin b q),tape⟩)=_
      simp [step,mask_transition_match,selectedTransition,selectedConf]

theorem mask_steps_match (b : Bool) (C : Config 10) (t : Nat) :
    steps maskMachine (selectedConf b C) t=
      selectedConf b (steps (scanMachine (selectedRule b)) C t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps_succ,ih,mask_step_match,steps_succ]

theorem mask_initial (b : Bool) (x y : List Bool) :
    step maskMachine (initConfig maskMachine (b::prepareBits x y))=
      selectedConf b (startAt [.blank] (prepareRows x y) false) := by
  change step maskMachine ⟨.running maskMachine.start,⟨[],bitToSymbol b,(prepareBits x y).map bitToSymbol⟩⟩=_
  rw [prepareBits_map]
  cases b <;> cases x <;> cases y <;> rfl

theorem skip_output (x y : List Bool) (h:x.length=y.length) (c : Bool) :
    scanOutput (selectedRule false) x y c=x := by
  induction x generalizing y c with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      change a::scanOutput (selectedRule false) xs ys false=_
      rw [ih ys (by simpa using h)]

theorem skip_control (x y : List Bool) (h:x.length=y.length) :
    finalControl (selectedRule false) x y false=false := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys => exact ih ys (by simpa using h)

def maskedSumRun (b : Bool) (x y : List Bool) : Config 21 :=
  steps maskMachine (initConfig maskMachine (b::prepareBits x y)) (3*x.length+2)

/-- The actual mask bit is read from the input, not passed as a machine
parameter. A single physical native TM computes one conditional
summand addition, with both input registers preserved (mask cell consumed) and carry explicitly
written in the final cell. -/
theorem native_masked_pass (b : Bool) (x y : List Bool) (h:x.length=y.length) :
    let conf:=maskedSumRun b x y
    conf.state=.halted .accept ∧ conf.tape.right=[] ∧
      outputBits (conf.tape.left.reverse.drop 1)=
        (if b then (addPass x y false).bits else x) ∧
      conf.tape.head=bitToSymbol (if b then (addPass x y false).carry else false) := by
  have he : maskedSumRun b x y =
      selectedConf b (finishAt ((filledRows (selectedRule b) x y false).reverse++[.blank])
        (finalControl (selectedRule b) x y false)) := by
    unfold maskedSumRun
    rw [show 3*x.length+2=1+(3*x.length+1) by omega,
      steps_add maskMachine _ 1 (3*x.length+1)]
    change steps maskMachine (step maskMachine (initConfig maskMachine (b::prepareBits x y))) (3*x.length+1)=_
    rw [mask_initial,mask_steps_match,physical_scan _ x y _ false h]
  rw [he]
  simp only [selectedConf,finishAt,selectedState,List.reverse_append,List.reverse_reverse,
    List.reverse_singleton,List.singleton_append,List.drop_succ_cons,List.drop_zero]
  cases b
  · simp only [Bool.false_eq_true,if_false,outputBits_filled,skip_output _ _ h,skip_control _ _ h, and_self]
  · simp [selectedRule,outputBits_filled,addControl_eq,addOutput_eq]

#print axioms mask_transition_match
#print axioms mask_step_match
#print axioms mask_steps_match
#print axioms mask_initial
#print axioms skip_output
#print axioms skip_control
#print axioms native_masked_pass
end ATG.PaperIVPhysical1091
