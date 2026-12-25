import BinaryPVNamedPower
import GrammarCut

/-! Exact standard agreement of the genuine formed binary POW2 function
with the original marked raw target predicate, followed by the actual
standard/cut coordinate interpretation. -/
namespace ATG.BinaryPVNamedPowerExact
open ATG.BinaryPVNamedPower ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVCompositional
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.GrammarCYKAlgorithm ATG.PowerGrammarHorizon ATG.GrammarCut Filter
noncomputable section
set_option maxHeartbeats 1000000

theorem decode_zero_mark (k:Nat):decodeBits (List.replicate k false++[true])=2^k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change 2*decodeBits (List.replicate k false++[true])+0=_
    rw [ih,pow_succ]
    omega

theorem zero_mark_canon (k:Nat):Canon (List.replicate k false++[true]):=by
  right
  simp

theorem power_bits (k:Nat):(2^k:Nat).bits=List.replicate k false++[true]:=by
  rw [←decode_zero_mark k,decode_canon_bits _ (zero_mark_canon k)]

theorem raw_power_exact (a:Nat):
    evalCode rawPowerCode (fun _=>a)=1↔power2Raw a.bits (a.bits.length-1)=true:=by
  rw [raw_power_numeric,power2Raw_correct,P2Raw_standard]
  constructor
  · rintro ⟨⟨j,hj⟩,⟨k,hk⟩⟩
    have he:a.bits=List.replicate j false++[true]:=by rw [hj,power_bits]
    have hl:a.bits.length=j+1:=by simp [he]
    have hN:a.bits.length-1=j:=by omega
    rw [hN,he]
    exact ⟨(zero_marked_bits j).1,(zero_marked_bits j).2.1,
      ⟨k,by rw [Nat.size_eq_bits_len] at hN;exact hN.symm.trans hk⟩,
      (zero_marked_bits j).2.2⟩
  · rintro ⟨hl,hm,⟨k,hk⟩,hz⟩
    have he:=marked_zero_word _ _ hl hm hz
    have hd:=decode_bits a
    rw [he,decode_zero_mark] at hd
    exact ⟨⟨_,hd.symm⟩,⟨k,by rwa [Nat.size_eq_bits_len] at hk⟩⟩

theorem raw_power_bound (a:Nat):evalCode rawPowerCode (fun _=>a)≤1:=by
  change evalCode powerCode (fun _=>a)*evalCode powerCode (fun _=>evalCode predSizeCode (fun _=>a))≤1
  exact (Nat.mul_le_mul (power_bound _) (power_bound _)).trans (by decide)

theorem raw_power_value (a:Nat):evalCode rawPowerCode (fun _=>a)=(power2Raw a.bits (a.bits.length-1)).toNat:=by
  have h:=raw_power_exact a
  cases hh:power2Raw a.bits (a.bits.length-1) with
  | true=>exact h.mpr hh
  | false=>
    have hn:evalCode rawPowerCode (fun _=>a)≠1:=by intro he;have hh' :=h.mp he;rw [hh] at hh';contradiction
    have hb:=raw_power_bound a
    change evalCode rawPowerCode (fun _=>a)=0
    omega

theorem raw_power_cut (f:Nat→Nat)(hf:Retained f):
    cutCode rawPowerCode (fun _=>ofRetained f hf)=oneB↔
      ∀ᶠ i in (U:Filter Nat),power2Raw (f i).bits ((f i).bits.length-1)=true:=by
  have he:cutCode rawPowerCode (fun _=>ofRetained f hf)=oneB↔
      (cutCode rawPowerCode (fun _=>ofRetained f hf)).val=oneB.val:=
    ⟨congrArg Subtype.val,Subtype.ext⟩
  rw [he,cutCode_seq]
  change ofSeq (fun i=>evalCode rawPowerCode (fun _=>f i))=ofSeq (fun _=>1)↔_
  rw [seq_eq]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun i=>raw_power_exact (f i))

#print axioms decode_zero_mark
#print axioms zero_mark_canon
#print axioms power_bits
#print axioms raw_power_exact
#print axioms raw_power_bound
#print axioms raw_power_value
#print axioms raw_power_cut
end
end ATG.BinaryPVNamedPowerExact
