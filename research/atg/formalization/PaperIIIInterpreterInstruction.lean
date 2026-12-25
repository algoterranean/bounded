import PaperIIIInterpreterRuleStep

namespace ATGPaperIIIInterpreterInstruction
open PaperI.Native ATGPaperIIIInterpreterCode

/-- A non-commit raw bit moves only the input head, preserves both scanned
    work symbols and heads, and updates the phase and optional opcode bit. -/
theorem raw_bit_step (p o r m a i u v : Nat)
    (hp : p<95) (ho : o<16) (hr : r<2) (hm : m<2) (ha : a<2)
    (hi : i=1∨i=2) :
    BRow (state p o r m a) i u v =
      ⟨state (p+1) (if sample p then (2*o+bitInput i)%16 else o) r m a,[u,v,2,1,1,0]⟩ := by
  obtain ⟨hP,hO,hR,hM,hA⟩:=state_decode p o r m a (by omega) ho hr hm ha
  rcases hi with rfl|rfl <;> simp [BRow,hP,hO,hR,hM,hA,show p≠95 by omega,Nat.mul_comm]

theorem commit_bit_step (o r m a i u v : Nat)
    (ho : o<16) (hr : r<2) (hm : m<2) (ha : a<2) (hi : i=1∨i=2) :
    BRow (state 95 o r m a) i u v=command o r m a u v := by
  obtain ⟨hP,hO,hR,hM,hA⟩:=state_decode 95 o r m a (by decide) ho hr hm ha
  rcases hi with rfl|rfl <;> simp [BRow,hP,hO,hR,hM,hA]

theorem B_initial_sentinel (u v : Nat) : BRow 0 0 u v=⟨0,[u,v,2,1,1,0]⟩ := rfl

theorem B_terminal_sentinel (s u v : Nat) : BRow s 3 u v=⟨Bq,[u,v,1,1,1,2]⟩ := rfl

def sensorBit (bits : Nat→Bool) (p : Nat) := if bits p then 1 else 0
def buffer (bits : Nat→Bool) : Nat→Nat
  | 0=>0
  | k+1=>if sample k then (2*buffer bits k+sensorBit bits k)%16 else buffer bits k

theorem sensorBit_bound (bits : Nat→Bool) (p : Nat) : sensorBit bits p<2 := by
  unfold sensorBit;split <;> decide

theorem buffer_bound (bits : Nat→Bool) (k : Nat) : buffer bits k<16 := by
  induction k with
  | zero=>simp [buffer]
  | succ k ih=>
    unfold buffer
    split
    · exact Nat.mod_lt _ (by decide)
    · exact ih

/- All 95 non-commit phases collect exactly the four sixth-block bits in
    big-endian order. No assumption on the other 91 raw input bits. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem buffer95 (bits : Nat→Bool) :
    buffer bits 95=8*sensorBit bits 5+4*sensorBit bits 29+2*sensorBit bits 53+sensorBit bits 77 := by
  have hb0:=sensorBit_bound bits 5
  have hb1:=sensorBit_bound bits 29
  have hb2:=sensorBit_bound bits 53
  have hb3:=sensorBit_bound bits 77
  simp [buffer,sample]
  omega

theorem phase_state_step (bits : Nat→Bool) (r m a k u v : Nat)
    (hr : r<2) (hm : m<2) (ha : a<2) (hk : k<95) :
    BRow (state k (buffer bits k) r m a) (if bits k then 2 else 1) u v =
      ⟨state (k+1) (buffer bits (k+1)) r m a,[u,v,2,1,1,0]⟩ := by
  have hi : (if bits k then 2 else 1)=1∨(if bits k then 2 else 1)=2 := by cases bits k <;> simp
  rw [raw_bit_step k _ r m a _ u v hk (buffer_bound bits k) hr hm ha hi]
  have he : bitInput (if bits k then 2 else 1)=sensorBit bits k := by cases h:bits k <;> simp [h,bitInput,sensorBit]
  rw [he];rfl

theorem phase_commit_step (bits : Nat→Bool) (r m a u v : Nat)
    (hr : r<2) (hm : m<2) (ha : a<2) :
    BRow (state 95 (buffer bits 95) r m a) (if bits 95 then 2 else 1) u v =
      command (8*sensorBit bits 5+4*sensorBit bits 29+2*sensorBit bits 53+sensorBit bits 77) r m a u v := by
  have hi : (if bits 95 then 2 else 1)=1∨(if bits 95 then 2 else 1)=2 := by cases bits 95 <;> simp
  rw [commit_bit_step _ r m a _ u v (buffer_bound bits 95) hr hm ha hi,buffer95]

end ATGPaperIIIInterpreterInstruction
#print axioms ATGPaperIIIInterpreterInstruction.raw_bit_step
#print axioms ATGPaperIIIInterpreterInstruction.commit_bit_step
#print axioms ATGPaperIIIInterpreterInstruction.B_initial_sentinel
#print axioms ATGPaperIIIInterpreterInstruction.B_terminal_sentinel
#print axioms ATGPaperIIIInterpreterInstruction.sensorBit_bound
#print axioms ATGPaperIIIInterpreterInstruction.buffer_bound
#print axioms ATGPaperIIIInterpreterInstruction.buffer95
#print axioms ATGPaperIIIInterpreterInstruction.phase_state_step
#print axioms ATGPaperIIIInterpreterInstruction.phase_commit_step
