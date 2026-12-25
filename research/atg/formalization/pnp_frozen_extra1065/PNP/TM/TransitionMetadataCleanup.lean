import PNP.TM.TransitionMetadataLoad
import PNP.TM.UnaryBankClear

/-! Remove both copies of transition metadata and return to the preserved
binary master's first bit. The context, generated output and right frame stay
intact. Reclaimed cells become explicit blank space in the two respective
reservations. The final exterior blank is described exactly before quotienting
by tape equivalence. -/

namespace PNP.TM.TransitionMetadataCleanup

open PNP.Strings PNP.Complexity Tape SegmentScan FramedOutput

def release : TM 2 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,.blank,.right⟩
    | 1,.mark => ⟨.halted .accept,.mark,.right⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

theorem release_run (rest left : List Symbol) :
    steps release ⟨.running release.start,FramedSourceLoop.marked (.mark :: rest) left⟩ 2 =
      ⟨.halted .accept,fromRight (.mark :: .blank :: left) rest⟩ := by
  cases rest <;> rfl

def clearContext : TM 135 := UnaryFieldOutput.through (UnaryBankClear.machine 3) 7
def tail : TM 109 := seq (UnaryBankClear.machine 3) release
def returning : TM 120 := seq (MarkedFieldOutput.backward 5) tail
def machine : TM 255 := seq clearContext returning

def freed (q s d : Nat) := q+s+d+3
def clearRuntime (q s d : Nat) (context : List Nat) (written : Nat) :=
  UnaryBankClear.runtime [q,s,d] 0 written+2*context.sum+28
def runtime (q s d : Nat) (master : BitString) (gap : Nat) (context : List Nat) (written : Nat) :=
  clearRuntime q s d context written +
  MarkedFieldOutput.volume (TransitionMetadataLoad.bridge q s d master (gap+1))+11 +
  UnaryBankClear.runtime [q,s,d] 0 master.length+2

def outputTape (master : BitString) (gap : Nat) (context : List Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :=
  fromRight (.mark :: .blank :: left)
    (master.map bitToSymbol ++ List.replicate gap .blank ++ .mark :: UnaryFieldOutput.data context 0 word capacity right)

theorem freed_eq (q s d : Nat) : UnaryBankClear.freed [q,s,d] 0 = freed q s d := by
  simp only [UnaryBankClear.freed,freed,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  omega

theorem clear_run (q s d : Nat) (context : List Nat) (word : BitString) (spare : Nat)
    (left right : List Symbol) (hlen : context.length=7) :
    ∃ k, k ≤ clearRuntime q s d context word.length ∧
      steps clearContext ⟨.running clearContext.start,
        UnaryFieldOutput.tape (context ++ [q,s,d]) 0 word (spare+1) left right⟩ k =
        ⟨.halted .accept,UnaryFieldOutput.tape context 0 word (spare+freed q s d+1) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := UnaryBankClear.run [q,s,d] 0 word spare (UnaryFieldOutput.frame context left) right
  rw [freed_eq] at ht
  obtain ⟨k,hk,hr⟩ := UnaryFieldOutput.through_transform_run (UnaryBankClear.machine 3) context [q,s,d] []
    0 0 word word (spare+1) (spare+freed q s d+1) left right a ht
  rw [hlen,List.append_nil] at hr
  exact ⟨k,by simp only [clearRuntime]; rw [hlen] at hk; omega,hr⟩

theorem run (q s d : Nat) (master : BitString) (gap : Nat) (context : List Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hlen : context.length=7) :
    ∃ k, k ≤ runtime q s d master gap context word.length ∧
      steps machine ⟨.running machine.start,
        UnaryFieldOutput.tape (context ++ [q,s,d]) 0 word (spare+1)
          (MarkedFieldOutput.frame (TransitionMetadataLoad.bridge q s d master (gap+1)) left) right⟩ k =
        ⟨.halted .accept,outputTape master (gap+freed q s d+1) context word (spare+freed q s d+1) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := clear_run q s d context word spare
    (MarkedFieldOutput.frame (TransitionMetadataLoad.bridge q s d master (gap+1)) left) right hlen
  obtain ⟨b,hb,hu⟩ := MarkedFieldOutput.backward_run (TransitionMetadataLoad.bridge q s d master (gap+1))
    (UnaryFieldOutput.data context 0 word (spare+freed q s d+1) right) left
    (TransitionMetadataLoad.prefix_clean q s d master (gap+1))
  have hlenBridge : (TransitionMetadataLoad.bridge q s d master (gap+1)).length=5 := rfl
  rw [hlenBridge] at hu hb
  have heq : MarkedFieldOutput.tape (TransitionMetadataLoad.bridge q s d master (gap+1))
      (UnaryFieldOutput.data context 0 word (spare+freed q s d+1) right) left =
      TransitionMetadataLoad.inputTape q s d master (gap+1) context word (spare+freed q s d+1) left right := by
    rw [TransitionMetadataLoad.input_eq]
    simp only [MarkedFieldOutput.tape,MarkedFieldOutput.data_append,MarkedFieldOutput.unary_data]
  rw [heq] at hu
  obtain ⟨c,hc,hv⟩ := UnaryBankClear.run [q,s,d] 0 master gap left
    (.mark :: UnaryFieldOutput.data context 0 word (spare+freed q s d+1) right)
  rw [freed_eq] at hv
  have hw := release_run
    (master.map bitToSymbol ++ List.replicate (gap+freed q s d+1) .blank ++
      .mark :: UnaryFieldOutput.data context 0 word (spare+freed q s d+1) right) left
  obtain ⟨cd,hcd,hcdt⟩ := seq_bounded_runs (UnaryBankClear.machine 3) release _ _ _ c 2 .accept hv hw
  obtain ⟨bcd,hbcd,hbcdt⟩ := seq_bounded_runs (MarkedFieldOutput.backward 5) tail _ _ _ b cd .accept hu hcdt
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs clearContext returning _ _ _ a bcd .accept ht hbcdt
  exact ⟨k,by simp only [runtime]; omega,hr⟩

def polynomial : Polynomial := Polynomial.add (Polynomial.scalarMul 2 (UnaryBankClear.polynomial 3)) [42,3]

theorem runtime_le (q s d : Nat) (master : BitString) (gap : Nat) (context : List Nat) (written n : Nat)
    (h : q+s+d+master.length+gap+context.sum+10+written ≤ n) :
    runtime q s d master gap context written ≤ polynomial.eval n := by
  have h1 := UnaryBankClear.runtime_le [q,s,d] 0 written n (by
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]; omega)
  have h2 := UnaryBankClear.runtime_le [q,s,d] 0 master.length n (by
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]; omega)
  change _ ≤ (UnaryBankClear.polynomial 3).eval n at h1 h2
  simp only [runtime,clearRuntime,TransitionMetadataLoad.bridge_volume,polynomial,
    Polynomial.eval_add,Polynomial.eval_scalarMul]
  change _ ≤ 2*(UnaryBankClear.polynomial 3).eval n+(42+n*(3+n*0))
  omega

theorem output_equiv (master : BitString) (gap : Nat) (context : List Nat) (word : BitString)
    (capacity : Nat) (right : List Symbol) :
    TapeEquiv (outputTape master gap context word capacity [] right)
      (fromRight [.mark] (master.map bitToSymbol ++ List.replicate gap .blank ++
        .mark :: UnaryFieldOutput.data context 0 word capacity right)) := by
  have hl : ListEquiv [.mark,.blank] [.mark] := trailing_blanks_equiv [.mark] 1
  unfold outputTape
  generalize master.map bitToSymbol ++ List.replicate gap .blank ++
    .mark :: UnaryFieldOutput.data context 0 word capacity right = rest
  change TapeEquiv (fromRight [.mark,.blank] rest) (fromRight [.mark] rest)
  cases rest <;> exact ⟨rfl,hl,ListEquiv.refl _⟩

end PNP.TM.TransitionMetadataCleanup
