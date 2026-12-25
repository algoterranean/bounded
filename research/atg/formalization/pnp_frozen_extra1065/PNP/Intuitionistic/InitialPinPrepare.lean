import PNP.Intuitionistic.InitialPinRegisters
import PNP.Intuitionistic.BinaryFieldCopy

/-! Physically prepare the initial-pin generator from the parsed binary input
and retained eight-field bank. This constructs the counts, copies the input
past them, closes its source segment and returns to the first required count.
The original binary input and all eight original fields remain in the frame. -/
namespace PNP.Intuitionistic.SATArithmetic.InitialPinPrepare

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.FramedOutput

def inputTape (states start : Nat) (input : BitString) (clock capacity : Nat) (left right : List Symbol) : Tape :=
  BinarySpan.tape input (UnaryFieldOutput.data (InitialPinRegisters.original states start input clock) 0 [] capacity right) left
def frame (states start : Nat) (input : BitString) (clock : Nat) (left : List Symbol) : List Symbol :=
  UnaryFieldOutput.frame (InitialPinRegisters.original states start input clock) (BinarySpan.frame input left)
def outputTape (states start : Nat) (input : BitString) (clock capacity : Nat) (left right : List Symbol) : Tape :=
  BitmapPrefix.tape (InitialPinRegisters.counts states start input clock) input 0 [] capacity
    (frame states start input clock left) right

def arithmetic := seq BinarySpan.inward InitialPinRegisters.machine
def sourceCursor : TM 3 := seq BinarySpan.outward BinarySourceSetup.enter
def copy := seq sourceCursor (BinaryFieldCopy.machine 12)
def close : TM 19 := seq (FixedFrameScan.rightMachine 13) BinarySourceSetup.machine
def finish : TM 30 := seq close (MarkedFieldOutput.backward 5)
def copyFinish := seq copy finish
def machine := seq arithmetic copyFinish

def space (states start : Nat) (input : BitString) (clock : Nat) : Nat :=
  InitialPinRegisters.space states start input clock+input.length+2
def runtime (states start : Nat) (input : BitString) (clock : Nat) : Nat :=
  InitialPinRegisters.runtime states start input clock 0+
  BinaryFieldCopy.runtime (InitialPinRegisters.fields states start input clock) (clock+1) input.length 0+
  4*input.length+(InitialPinRegisters.fields states start input clock).sum+(clock+1)+
  (InitialPinRegisters.counts states start input clock).sum+35

theorem sourceCursor_run (input : BitString) (fields : List Nat) (index capacity : Nat) (left right : List Symbol) :
    ∃ k, k≤input.length+3 ∧
      steps sourceCursor ⟨.running sourceCursor.start,UnaryFieldOutput.tape fields index [] capacity
        (BinarySpan.frame input left) right⟩ k=
          ⟨.halted .accept,BinaryFieldCopy.cursor input fields index [] capacity (.mark::left) right⟩ := by
  have he : steps BinarySourceSetup.enter ⟨.running BinarySourceSetup.enter.start,
      BinarySpan.tape input (UnaryFieldOutput.data fields index [] capacity right) left⟩ 1=
        ⟨.halted .accept,BinaryFieldCopy.cursor input fields index [] capacity (.mark::left) right⟩ := by
    cases input <;> rfl
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs BinarySpan.outward BinarySourceSetup.enter _ _ _ (input.length+2) 1 .accept
    (BinarySpan.outward_run input (UnaryFieldOutput.data fields index [] capacity right) left) he
  exact ⟨k,by omega,ht⟩

theorem copied_layout (states start : Nat) (input : BitString) (clock capacity : Nat) (left right : List Symbol) :
    UnaryFieldOutput.tape (InitialPinRegisters.fields states start input clock) (clock+1) input capacity
      (BinarySpan.frame input left) right=
    MarkedFieldOutput.tape (MarkedFieldOutput.unary
      (InitialPinRegisters.original states start input clock++InitialPinRegisters.counts states start input clock))
      (input.map bitToSymbol++List.replicate capacity .blank++right) (BinarySpan.frame input left) := rfl

theorem frame_split (states start : Nat) (input : BitString) (clock : Nat) (left : List Symbol) :
    MarkedFieldOutput.frame (MarkedFieldOutput.unary
      (InitialPinRegisters.original states start input clock++InitialPinRegisters.counts states start input clock))
      (BinarySpan.frame input left)=
    MarkedFieldOutput.frame (MarkedFieldOutput.unary (InitialPinRegisters.counts states start input clock))
      (frame states start input clock left) := by
  simp only [frame,InitialPinRegisters.original,ParsedMachineRegisters.fields,ParsedWindowRegisters.fields,
    InitialPinRegisters.counts,MarkedFieldOutput.unary,MarkedFieldOutput.frame,UnaryFieldOutput.frame,
    List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.reverse_replicate,RemoteUnaryAppend.innerFrame]

theorem finish_run (states start : Nat) (input : BitString) (clock spare : Nat) (left right : List Symbol) :
    ∃ k, k≤(InitialPinRegisters.fields states start input clock).sum+(clock+1)+
        (InitialPinRegisters.counts states start input clock).sum+2*input.length+30 ∧
      steps finish ⟨.running finish.start,UnaryFieldOutput.tape (InitialPinRegisters.fields states start input clock)
        (clock+1) input (spare+2) (BinarySpan.frame input left) right⟩ k=
          ⟨.halted .accept,outputTape states start input clock spare left right⟩ := by
  let bank := InitialPinRegisters.original states start input clock++InitialPinRegisters.counts states start input clock
  let copied := input.map bitToSymbol++List.replicate (spare+2) .blank++right
  have ht := MarkedFieldOutput.forward_run (MarkedFieldOutput.unary bank) copied
    (BinarySpan.frame input left) (MarkedFieldOutput.unary_clean _)
  have hlen : (MarkedFieldOutput.unary bank).length=13 := rfl
  rw [hlen,MarkedFieldOutput.unary_volume,frame_split] at ht
  have hu := BinarySourceSetup.run input spare
    (MarkedFieldOutput.frame (MarkedFieldOutput.unary (InitialPinRegisters.counts states start input clock))
      (frame states start input clock left)) right
  obtain ⟨a,ha,hv⟩ := seq_bounded_runs (FixedFrameScan.rightMachine 13) BinarySourceSetup.machine
    _ _ _ (bank.sum+13+1) (2*input.length+5) .accept ht hu
  let tail := input.map bitToSymbol++ .mark:: .mark::(List.replicate spare .blank++right)
  obtain ⟨b,hb,hw⟩ := MarkedFieldOutput.backward_run
    (MarkedFieldOutput.unary (InitialPinRegisters.counts states start input clock)) tail
    (frame states start input clock left) (MarkedFieldOutput.unary_clean _)
  have hc : (MarkedFieldOutput.unary (InitialPinRegisters.counts states start input clock)).length=5 := rfl
  rw [hc,MarkedFieldOutput.unary_volume] at hb
  rw [hc] at hw
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs close (MarkedFieldOutput.backward 5) _ _ _ a b .accept hv hw
  have hsum : bank.sum=(InitialPinRegisters.fields states start input clock).sum+(clock+1) := by
    have h := congrArg List.sum (InitialPinRegisters.fields_counts states start input clock)
    simpa only [bank,List.sum_append_nat,List.sum_cons,List.sum_nil,Nat.add_zero] using h.symm
  refine ⟨k,by omega,?_⟩
  rw [←copied_layout] at hr
  exact hr

theorem run (states start : Nat) (input : BitString) (clock spare : Nat) (left right : List Symbol) :
    ∃ k, k≤runtime states start input clock ∧
      steps machine ⟨.running machine.start,inputTape states start input clock
        (space states start input clock+spare+1) left right⟩ k=
          ⟨.halted .accept,outputTape states start input clock (spare+min (states+1) start+1) left right⟩ := by
  let cap := input.length+spare+2
  let refund := min (states+1) start
  obtain ⟨a,ha,ht⟩ := InitialPinRegisters.run states start input [] clock cap (BinarySpan.frame input left) right
  obtain ⟨b,hb,hu⟩ := seq_bounded_runs BinarySpan.inward InitialPinRegisters.machine _ _ _ (input.length+2) a .accept
    (BinarySpan.inward_run input (UnaryFieldOutput.data (InitialPinRegisters.original states start input clock) 0 []
      (InitialPinRegisters.space states start input clock+cap+1) right) left) ht
  obtain ⟨c,hc,hv⟩ := sourceCursor_run input (InitialPinRegisters.fields states start input clock) (clock+1)
    (cap+refund+1) left right
  obtain ⟨d,hd,hw⟩ := BinaryFieldCopy.run input (InitialPinRegisters.fields states start input clock) (clock+1) []
    (spare+refund+3) (.mark::left) right
  have he : input.length+(spare+refund+3)=cap+refund+1 := by dsimp [cap]; omega
  rw [he] at hw
  simp only [List.nil_append] at hw
  obtain ⟨e,he',hz⟩ := seq_bounded_runs sourceCursor (BinaryFieldCopy.machine 12) _ _ _ c d .accept hv hw
  obtain ⟨f,hf,hx⟩ := finish_run states start input clock (spare+refund+1) left right
  have he2 : spare+refund+1+2=spare+refund+3 := by omega
  rw [he2] at hx
  obtain ⟨g,hg,hy⟩ := seq_bounded_runs copy finish _ _ _ e f .accept hz hx
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs arithmetic copyFinish _ _ _ b g .accept hu hy
  refine ⟨k,?_,?_⟩
  · simp only [List.length_nil] at ha hd
    simp only [runtime]; omega
  · have hs : InitialPinRegisters.space states start input clock+cap+1=space states start input clock+spare+1 := by
      dsimp [cap,space]; omega
    simpa only [hs] using hr

def polynomial : Polynomial := Polynomial.add InitialPinRegisters.polynomial
  (Polynomial.add (Polynomial.compose BinaryFieldCopy.polynomial [20,5]) [100,20])
def spacePolynomial : Polynomial := [11,4]

theorem bounds (states start : Nat) (input : BitString) (clock limit : Nat)
    (h : (InitialPinRegisters.original states start input clock).sum+8+input.length≤limit) :
    runtime states start input clock≤polynomial.eval limit ∧
      space states start input clock≤spacePolynomial.eval limit := by
  have ha := (InitialPinRegisters.bounds states start input clock 0 limit (by omega)).1
  have hs : states+start+input.length+clock≤(InitialPinRegisters.original states start input clock).sum := by
    simp only [InitialPinRegisters.original,ParsedMachineRegisters.fields,ParsedWindowRegisters.fields,
      List.sum_append_nat,List.sum_cons,List.sum_nil]; omega
  have hfields : (InitialPinRegisters.fields states start input clock).sum≤
      (InitialPinRegisters.original states start input clock).sum+start+states+input.length+2*clock+4 := by
    simp only [InitialPinRegisters.fields,List.sum_append_nat,List.sum_cons,List.sum_nil]; omega
  have hcounts : (InitialPinRegisters.counts states start input clock).sum≤start+states+input.length+3*clock+5 := by
    simp only [InitialPinRegisters.counts,List.sum_cons,List.sum_nil]; omega
  have hb := BinaryFieldCopy.runtime_le (InitialPinRegisters.fields states start input clock) (clock+1) input.length 0
    (20+5*limit) (by change _+12+_+_+_≤_; omega)
  constructor
  · simp only [runtime,polynomial,Polynomial.eval_add,Polynomial.eval_compose,Polynomial.eval,
      Nat.mul_zero,Nat.add_zero,Nat.mul_comm limit 5,Nat.mul_comm limit 20]
    omega
  · simp only [space,InitialPinRegisters.space,spacePolynomial,Polynomial.eval]; omega

theorem input_blank_tail (states start : Nat) (input : BitString) (clock capacity : Nat) (left : List Symbol) :
    TapeEquiv (inputTape states start input clock capacity left []) (inputTape states start input clock 0 left []) := by
  refine ⟨rfl,ListEquiv.refl _,?_⟩
  change ListEquiv (input.map bitToSymbol++ .mark::UnaryFieldOutput.data _ 0 [] capacity [])
    (input.map bitToSymbol++ .mark::UnaryFieldOutput.data _ 0 [] 0 [])
  have h := append_equiv (input.map bitToSymbol++[.mark])
    (show ListEquiv (UnaryFieldOutput.data (InitialPinRegisters.original states start input clock) 0 [] capacity [])
        (UnaryFieldOutput.data (InitialPinRegisters.original states start input clock) 0 [] 0 []) by
      rw [UnaryFieldOutput.data_blank_tail]; exact trailing_blanks_equiv _ _)
  simpa only [List.append_assoc,List.singleton_append] using h

theorem run_blank_tail (states start : Nat) (input : BitString) (clock : Nat) (left : List Symbol) :
    ∃ k, k≤runtime states start input clock ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape states start input clock 0 left []⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (outputTape states start input clock 0 left []) := by
  obtain ⟨k,hk,ht⟩ := run states start input clock 0 left []
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine
    (input_blank_tail states start input clock (space states start input clock+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (BitmapPrefix.tape_blank_tail _ _ _ _ _ _)⟩

def generate := seq machine InitialPinSource.machine

theorem generate_run (M : EffNTM n) (input : BitString) (clock : Nat) (left : List Symbol) :
    ∃ k, k≤runtime n M.start.val input clock+InitialPinSource.runtime M input clock ∧ ∃ actual,
      steps generate ⟨.running generate.start,inputTape n M.start.val input clock 0 left []⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (layout (TableauHistory.rowWidth n (WindowHistory.width input clock)) (InitialPinSource.bits M input clock) 0
            (InitialPinSource.frame M input clock (frame n M.start.val input clock left)) []) := by
  obtain ⟨a,ha,middleTape,ht,he⟩ := run_blank_tail n M.start.val input clock left
  obtain ⟨b,hb,out,hu,he'⟩ := InitialPinSource.run_blank_tail M input clock (frame n M.start.val input clock left)
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv InitialPinSource.machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs machine InitialPinSource.machine _ _ _ a b .accept ht hv
  exact ⟨k,by omega,actual,hr,he''.trans he'⟩

end PNP.Intuitionistic.SATArithmetic.InitialPinPrepare
