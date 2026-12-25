import PNP.Intuitionistic.ParsedInitialPin

/-! Expose every retained initial-pin field as one fixed marked bank. The
37-state return machine crosses the actual bitmap, copied input, count fields
and original registers without changing their contents or the source output. -/
namespace PNP.Intuitionistic.SATArithmetic.InitialPinBank

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.FramedOutput
open MarkedFieldOutput

def fields (raw input : BitString) (M : EffNTM n) (clock padding : Nat) : List (List Symbol) :=
  [ParsedMachineRegisters.span raw padding,input.map bitToSymbol]++
  unary (InitialPinRegisters.original n M.start.val input clock)++
  unary (InitialPinSource.fields M input clock)++
  [input.map bitToSymbol,[],(InitialPinSource.values M input clock).map bitToSymbol]

theorem length (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    (fields raw input M clock padding).length=18 := rfl

theorem clean_bits (word : BitString) : ∀ s∈word.map bitToSymbol, s≠.mark := by
  intro s hs; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs; cases b <;> decide

theorem clean (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    FixedFrameScan.Clean (fields raw input M clock padding) := by
  apply clean_append
  · apply clean_append
    · apply clean_append
      · intro f hf s hs
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl
        · rcases List.mem_append.mp hs with hs | hs
          · exact clean_bits raw s hs
          · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; decide
        · exact clean_bits input s hs
      · exact unary_clean _
    · exact unary_clean _
  · intro f hf s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact clean_bits input s hs
    · exact False.elim (List.not_mem_nil hs)
    · exact clean_bits _ s hs

theorem frame_eq (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    frame (fields raw input M clock padding) []=ParsedInitialPin.finalFrame raw input M clock padding := by
  simp only [fields,frame,unary,InitialPinRegisters.original,ParsedMachineRegisters.fields,ParsedWindowRegisters.fields,
    InitialPinSource.fields,ParsedInitialPin.finalFrame,InitialPinSource.frame,InitialPinSource.bitmapFrame,
    InitialRowBitmap.frame,ParsedInitialPin.preparedFrame,InitialPinPrepare.frame,UnaryFieldOutput.frame,
    ParsedInitialPin.masterFrame,BinarySpan.frame,RemoteUnaryAppend.innerFrame,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.reverse_replicate,List.reverse_nil]

theorem volume_eq (raw input : BitString) (M : EffNTM n) (clock padding : Nat) :
    volume (fields raw input M clock padding)=raw.length+padding+3*n+M.start.val+11*input.length+19*clock+35 := by
  have hs := M.start.isLt
  simp only [fields,volume_append,unary_volume,volume_cons,show volume []=0 from rfl,
    ParsedMachineRegisters.span,List.length_append,List.length_map,List.length_replicate,List.length_nil,
    InitialPinRegisters.original,ParsedMachineRegisters.fields,ParsedWindowRegisters.fields,InitialPinSource.fields,
    List.sum_append_nat,List.sum_cons,List.sum_nil,InitialPinSource.values,PinnedRowSource.values_length,
    TableauHistory.rowWidth,WindowHistory.width]
  omega

def machine : TM 37 := MarkedFieldOutput.backward 18

theorem run (raw input word : BitString) (M : EffNTM n) (clock padding index capacity : Nat) (right : List Symbol) :
    ∃ k, k≤volume (fields raw input M clock padding)+37 ∧
      steps machine ⟨.running machine.start,layout index word capacity (ParsedInitialPin.finalFrame raw input M clock padding) right⟩ k=
        ⟨.halted .accept,tape (fields raw input M clock padding) (RemoteAdd.suffix index word capacity right) []⟩ := by
  obtain ⟨k,hk,ht⟩ := backward_run (fields raw input M clock padding) (RemoteAdd.suffix index word capacity right) []
    (clean raw input M clock padding)
  rw [length] at hk ht
  rw [frame_eq] at ht
  exact ⟨k,by omega,ht⟩

end PNP.Intuitionistic.SATArithmetic.InitialPinBank
