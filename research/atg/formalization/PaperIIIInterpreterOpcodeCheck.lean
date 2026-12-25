import PaperIIIInterpreterCommandCheckpoint
import PaperIIIInterpreterInput

namespace ATGPaperIIIInterpreterOpcodeCheck
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanBlock
open ATGPaperIIIInterpreterInstruction ATGPaperIIIInterpreterChronology ATGPaperIIIInterpreterCheckpoint
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterHost ATGPaperIIIInterpreterSchedule

theorem sensor_position (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (j : M.Num) (k : Nat) :
    rawCommand M j (24*k+5)=posM M (M.add (M.mul (nv M 4) j) (nv M k)) 5 := by
  let BF:=basic_facts M HV s
  unfold rawCommand posM
  rw [mul_add BF HV s,←mul_assoc BF HV s,nv_mul BF,nv_mul BF,add_assoc BF HV s,nv_add BF]
  
theorem host_sensor_bit (M : Model) (HV : Satisfies M V0.Axiom) (x : M.Num) (F X : M.Str)
    (H : HostSem M x F X) (j : M.Num) (k : Nat)
    (hk : strict M (M.add (M.mul (nv M 4) j) (nv M k)) x) :
    commandBits M F j (24*k+5)=readBit M X (M.add (M.mul (nv M 4) j) (nv M k)) := by
  classical
  unfold commandBits
  rw [sensor_position M HV (fun _=>X)]
  have h := host_full_sensor M HV x F X H _ hk
  simp [readBit,h]

theorem opBit_word (o : Nat) (ho : o<16) :
    8*(if opBit o 0 then 1 else 0)+4*(if opBit o 1 then 1 else 0)+
    2*(if opBit o 2 then 1 else 0)+(if opBit o 3 then 1 else 0)=o := by
  have h : ∀ o : Fin 16,8*(if opBit o.val 0 then 1 else 0)+4*(if opBit o.val 1 then 1 else 0)+
      2*(if opBit o.val 2 then 1 else 0)+(if opBit o.val 3 then 1 else 0)=o.val := by decide
  exact h ⟨o,ho⟩

/-- The genuine supplied B host and encoded stream determine the actual
    opcode at each actual model command slot, including nonstandard slots. -/
theorem encoded_opcode_at (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F : M.Str) (H : HostSem M x F X) (D : EncodedStream M g d I G E X)
    (hx : M.le (streamBlocks M g d) x) (S : Slot M) (hS : SlotWell M g d S)
    (ho : opcode M I G E S<16) :
    opcodeAt M F (slotAddr M g S)=opcode M I G E S := by
  classical
  let BF:=basic_facts M HV (fun _=>X)
  have he (k : Nat) (hk : k<4) :
      commandBits M F (slotAddr M g S) (24*k+5)=opBit (opcode M I G E S) k := by
    have hlt := strict_le_trans BF HV (fun _=>X) _ _ _ (blockIndex_bound M HV (fun _=>X) g d S hS k hk) hx
    rw [host_sensor_bit M HV x F X H _ k hlt]
    have h := D.2 S hS k hk
    change M.bit (M.add (M.mul (nv M 4) (slotAddr M g S)) (nv M k)) X ↔ _ at h
    simp [readBit,h]
  unfold opcodeAt sensorBit
  rw [←show 24*0+5=5 by decide,he 0 (by decide),←show 24*1+5=29 by decide,he 1 (by decide),
    ←show 24*2+5=53 by decide,he 2 (by decide),←show 24*3+5=77 by decide,he 3 (by decide)]
  exact opBit_word _ ho

end ATGPaperIIIInterpreterOpcodeCheck
#print axioms ATGPaperIIIInterpreterOpcodeCheck.sensor_position
#print axioms ATGPaperIIIInterpreterOpcodeCheck.host_sensor_bit
#print axioms ATGPaperIIIInterpreterOpcodeCheck.opBit_word
#print axioms ATGPaperIIIInterpreterOpcodeCheck.encoded_opcode_at
