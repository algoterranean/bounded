import PNP.Intuitionistic.TransitionStateGuard

/-! Append fixed source-format flags at the retained-context cursor. The
master, seven registers, zero accumulator and persistent action are preserved. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionSourceTags

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open MarkedFieldOutput
open TransitionStateGuard (preceding preceding_length preceding_volume preceding_clean)

def invoke (M : TM m) := seq TransitionActionAdvance.enter (seq (through M 8) ThreeIndexSetup.exit)

theorem invoke_run (M : TM m) (r : Registers) (master word output : BitString)
    (gap capacity finalCapacity action k : Nat) (right : List Symbol)
    (ht : steps M ⟨.running M.start,FramedOutput.layout 0 word capacity (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)⟩ k=
      ⟨.halted .accept,FramedOutput.layout 0 output finalCapacity (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)⟩) :
    ∃ j, j≤k+2*volume (preceding r master gap)+34 ∧
      steps (invoke M) ⟨.running (invoke M).start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ j=
        ⟨.halted .accept,TransitionIndexSetup.inputTape r master output gap finalCapacity action right⟩ := by
  have hd (w : BitString) (cap : Nat) :
      data (preceding r master gap) (RemoteAdd.suffix 0 w cap (TransitionIndexSetup.persistent action right))=
        TransitionIndexSetup.source r master w gap cap action right := by
    simp only [preceding,data_append,data,unary_data,TransitionIndexSetup.source]
  have hn : ∃ first later, TransitionIndexSetup.source r master word gap capacity action right=first::later := by
    unfold TransitionIndexSetup.source
    cases TransitionIndexSetup.span master gap with
    | nil => exact ⟨_,_,rfl⟩
    | cons x xs => exact ⟨x,_,rfl⟩
  obtain ⟨first,later,hs⟩ := hn
  have h0 : steps TransitionActionAdvance.enter ⟨.running TransitionActionAdvance.enter.start,
      TransitionIndexSetup.inputTape r master word gap capacity action right⟩ 1=
      ⟨.halted .accept,tape (preceding r master gap) (RemoteAdd.suffix 0 word capacity (TransitionIndexSetup.persistent action right)) []⟩ := by
    simpa only [TransitionIndexSetup.inputTape,tape,hd,hs] using TransitionActionAdvance.enter_run first later []
  obtain ⟨a,ha,h1⟩ := through_run M (preceding r master gap)
    (RemoteAdd.suffix 0 word capacity (TransitionIndexSetup.persistent action right))
    (RemoteAdd.suffix 0 output finalCapacity (TransitionIndexSetup.persistent action right)) [] k (preceding_clean r master gap) ht
  rw [preceding_length] at h1
  have h2 : steps ThreeIndexSetup.exit ⟨.running ThreeIndexSetup.exit.start,
      tape (preceding r master gap) (RemoteAdd.suffix 0 output finalCapacity (TransitionIndexSetup.persistent action right)) []⟩ 1=
      ⟨.halted .accept,TransitionIndexSetup.inputTape r master output gap finalCapacity action right⟩ := by
    simpa only [tape,hd,TransitionIndexSetup.inputTape] using
      ThreeIndexSetup.exit_run (TransitionIndexSetup.source r master output gap finalCapacity action right) []
  obtain ⟨b,hb,hu⟩ := seq_bounded_runs (through M 8) ThreeIndexSetup.exit _ _ _ a 1 .accept h1 h2
  obtain ⟨j,hj,hr⟩ := seq_bounded_runs TransitionActionAdvance.enter (seq (through M 8) ThreeIndexSetup.exit) _ _ _ 1 b .accept h0 hu
  exact ⟨j,by rw [preceding_length] at ha; omega,hr⟩

def bit (b : Bool) : TM 39 := invoke (FramedOutput.bit b)
def pair (a b : Bool) : TM 44 := invoke (FramedOutput.pair a b)
def bitRuntime (r : Registers) (master word : BitString) (gap : Nat) :=
  2*(master.length+gap+(TransitionDecodedCycle.context r).sum+word.length)+39
def pairRuntime (r : Registers) (master word : BitString) (gap : Nat) :=
  2*(master.length+gap+(TransitionDecodedCycle.context r).sum)+4*word.length+46

theorem bit_run (b : Bool) (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : 1≤capacity) :
    ∃ k, k≤bitRuntime r master word gap ∧
      steps (bit b) ⟨.running (bit b).start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,TransitionIndexSetup.inputTape r master (word++[b]) gap (capacity-1) action right⟩ := by
  have ht := FramedOutput.bit_run b 0 word (capacity-1) (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)
  rw [show capacity-1+1=capacity by omega] at ht
  obtain ⟨k,hk,hr⟩ := invoke_run (FramedOutput.bit b) r master word (word++[b]) gap capacity (capacity-1) action _ right ht
  exact ⟨k,by rw [preceding_volume] at hk; simp only [bitRuntime]; omega,hr⟩

theorem pair_run (a b : Bool) (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol)
    (hc : 2≤capacity) :
    ∃ k, k≤pairRuntime r master word gap ∧
      steps (pair a b) ⟨.running (pair a b).start,TransitionIndexSetup.inputTape r master word gap capacity action right⟩ k=
        ⟨.halted .accept,TransitionIndexSetup.inputTape r master (word++[a,b]) gap (capacity-2) action right⟩ := by
  obtain ⟨j,hj,ht⟩ := FramedOutput.pair_run a b 0 word (capacity-2) (frame (preceding r master gap) []) (TransitionIndexSetup.persistent action right)
  rw [show capacity-2+2=capacity by omega] at ht
  obtain ⟨k,hk,hr⟩ := invoke_run (FramedOutput.pair a b) r master word (word++[a,b]) gap capacity (capacity-2) action _ right ht
  exact ⟨k,by rw [preceding_volume] at hk; simp only [pairRuntime]; omega,hr⟩

def bitPolynomial : Polynomial := [39,2]
def pairPolynomial : Polynomial := [46,4]
theorem bitRuntime_le (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : master.length+gap+(TransitionDecodedCycle.context r).sum+word.length≤limit) :
    bitRuntime r master word gap≤bitPolynomial.eval limit := by simp only [bitRuntime,bitPolynomial,Polynomial.eval]; omega
theorem pairRuntime_le (r : Registers) (master word : BitString) (gap limit : Nat)
    (hn : master.length+gap+(TransitionDecodedCycle.context r).sum+word.length≤limit) :
    pairRuntime r master word gap≤pairPolynomial.eval limit := by simp only [pairRuntime,pairPolynomial,Polynomial.eval]; omega

end PNP.Intuitionistic.SATArithmetic.TransitionSourceTags
