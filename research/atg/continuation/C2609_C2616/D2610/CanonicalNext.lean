import InstrProducer
import RadixUnique
namespace D2610
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare
open ATG.BinaryPVSelect
open D2554.Formed D2562 D2578 D2586 D2602
noncomputable section
set_option maxHeartbeats 3000000

theorem stateDigit_as_digit (s p j:Nat):stateDigit s p j=D2570.digit (stateRadix s) p j:=by
  unfold stateDigit D2570.digit stateRadix;rw [Nat.pow_mul]
theorem state_reconstruct (s p:Nat)(h:p < outerBase s):
  encodeState s (stateDigit s p 0) (stateDigit s p 1) (stateDigit s p 2)
    (stateDigit s p 3) (stateDigit s p 4) (stateDigit s p 5) (stateDigit s p 6)=p:=by
  unfold encodeState
  simp only [stateDigit_as_digit]
  have hb:outerBase s=(stateRadix s)^7:=by unfold outerBase stateRadix;rw [Nat.pow_mul]
  exact seven_reconstruct _ _ (Nat.two_pow_pos _) (hb ▸ h)

def projectInstr (s r:Nat):Nat:=
  instr s (stateDigit s r 3) (stateDigit s r 4) (stateDigit s r 5) (stateDigit s r 6)

-- Exact normalization of ANY accepted stateful transition: its next
-- state is not independent data; it is forced by prior state and compact
-- metadata instruction. Produces the IDENTICAL original row.
theorem accepted_step_generated (i q r s:Nat)
    (H:evalCode D2586.stepCode ![i,q,r,s]=1):
    projectInstr s r < (B s)^4 ∧
    evalCode nextStateCode ![priorRow i q s,projectInstr s r,s]=r:=by
  obtain ⟨hi0,hi,hrow,htr⟩:=(stepCode_exact _ _ _ _).mp H
  let p:=priorRow i q s
  let t:=stateDigit s r 3
  let a:=stateDigit s r 4
  let b:=stateDigit s r 5
  let c:=stateDigit s r 6
  change transitionOK (stateDigit s p 0) (stateDigit s p 1) (stateDigit s p 2)
    (stateDigit s r 0) (stateDigit s r 1) (stateDigit s r 2) t a b c s at htr
  obtain ⟨hcommon,hdisj⟩:=htr
  obtain ⟨hk,hK,hQ,ha,hb,hc⟩:=hcommon
  have ht:t≤3:=by
    rcases hdisj with ⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_⟩ <;> omega
  have hs:1≤s.size:=by omega
  have hb4:4≤4*s.size:=by omega
  have hBt:3 < B s:=by
    unfold B
    have h:=Nat.pow_le_pow_right (n:=2) (by decide) hb4
    omega
  have hInstr:∀ v∈[t,a,b,c],v < B s:=by
    intro v hv
    simp at hv
    rcases hv with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨hIw,h0,h1,h2,h3⟩:=instr_exact s t a b c hInstr
  let inst:=projectInstr s r
  change instrDigit s inst 0=t at h0
  change instrDigit s inst 1=a at h1
  change instrDigit s inst 2=b at h2
  change instrDigit s inst 3=c at h3
  have hExt:instrDigit s inst 0=3→stateDigit s p 1+3≤s.size:=by
    rw [h0]
    intro ht3
    rcases hdisj with ⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨_,h⟩
    · omega
    · omega
    · omega
    · exact h.2.1.symm ▸ hK
  refine ⟨hIw,?_⟩
  change evalCode nextStateCode ![p,inst,s]=r
  rw [nextStateCode_exact s p inst hk hExt]
  unfold nextState
  simp only [h0,h1,h2,h3]
  have hre:=state_reconstruct s r hrow
  change encodeState s (stateDigit s r 0) (stateDigit s r 1) (stateDigit s r 2) t a b c=r at hre
  rcases hdisj with ⟨ht0,hsingle,_⟩|⟨ht1,hsingle,_⟩|⟨ht2,hsingle,_⟩|⟨ht3,hx⟩
  · have hnot:t≠3:=by omega
    rw [if_neg hnot]
    obtain ⟨hN,hK',hQ',_,_⟩:=hsingle
    rw [hN,hK',hQ'];exact hre
  · have hnot:t≠3:=by omega
    rw [if_neg hnot]
    obtain ⟨hN,hK',hQ',_,_⟩:=hsingle
    rw [hN,hK',hQ'];exact hre
  · have hnot:t≠3:=by omega
    rw [if_neg hnot]
    obtain ⟨hN,hK',hQ',_,_⟩:=hsingle
    rw [hN,hK',hQ'];exact hre
  · rw [if_pos ht3]
    obtain ⟨hN,hK',hQ',_⟩:=hx
    rw [←hQ',←hK',←hN];exact hre

-- Source-bound actual producer with no additional initial parameter.
-- Inputs i, existing packed prefix, compact instruction, paid s, raw.
def genPrev : Term 5:=digitIndex (stateFrame (.var 3)) (.var 3) (predT (.var 0)) (.var 1)
def genRow : Code 5:=.compose
  (chooseT (eqT (.var 0) z)
      (.app initialRowCode ![.var 4,.var 3])
      (.app nextStateCode ![genPrev,.var 2,.var 3]))

theorem genPrev_exact (i q u s raw:Nat)(h:i≤s.size):
  evalTerm genPrev ![i,q,u,s,raw]=priorRow i q s:=by
  rw [genPrev,digitIndex_exact]
  · rw [stateFrame_exact]
    change G2420.digit (outerBase s) q (evalCode predCode (fun _=>i))=_
    rw [pred_exact];rfl
  · change evalCode predCode (fun _=>i)≤s.size
    rw [pred_exact];omega

theorem genRow_exact (i q u s raw:Nat)(h:i≤s.size):
  evalCode genRow ![i,q,u,s,raw]=
    if i=0 then evalCode initialRowCode ![raw,s] else
      evalCode nextStateCode ![priorRow i q s,u,s]:=by
  let e:Args 5:=![i,q,u,s,raw]
  change evalTerm (chooseT (eqT (.var 0) z)
      (.app initialRowCode ![.var 4,.var 3])
      (.app nextStateCode ![genPrev,.var 2,.var 3])) e=_
  rw [chooseT_eval,eqT_eval]
  change (if (if i=0 then 1 else 0)=0 then
    evalCode nextStateCode (fun j=>evalTerm (![genPrev,.var 2,.var 3] j) e)
    else evalCode initialRowCode (fun j=>evalTerm (![.var 4,.var 3] j) e))=_
  rw [eval_vec2,eval_vec3,genPrev_exact _ _ _ _ _ h]
  by_cases hi:i=0 <;> simp [hi] <;> rfl

/-- Strong exact standard projection safety: every accepted original
    source-bound row can be reproduced by an instruction of FOUR small
    inner fields; the actual formed source-aware producer computes it. -/
theorem accepted_source_generated {raw:Nat}{db:List NativeERSound2537.Clause}
    (hp:NativeERSound2537.parseRaw raw.bits=some db)(s:Nat)
    (hw:2*raw.size+3≤s.size)(i q r:Nat)(hi:i≤s.size)
    (h:evalCode sourceStep ![i,q,r,s,raw]=1):
    ∃ u < (B s)^4,evalCode genRow ![i,q,u,s,raw]=r ∧
      evalCode sourceStep ![i,q,evalCode genRow ![i,q,u,s,raw],s,raw]=1:=by
  have hh:=(sourceStep_exact hp s hw i q r).mp h
  by_cases hi0:i=0
  · rw [if_pos hi0] at hh
    refine ⟨0,Nat.pow_pos (Nat.two_pow_pos _),?_,?_⟩
    · rw [genRow_exact _ _ _ _ _ hi,if_pos hi0,initialRowCode_exact hp s hw,hh.1]
    · rw [genRow_exact _ _ _ _ _ hi,if_pos hi0,initialRowCode_exact hp s hw,←hh.1]
      exact h
  · rw [if_neg hi0] at hh
    obtain ⟨hu,he⟩:=accepted_step_generated i q r s hh
    refine ⟨projectInstr s r,hu,?_,?_⟩
    · rw [genRow_exact _ _ _ _ _ hi,if_neg hi0,he]
    · rw [genRow_exact _ _ _ _ _ hi,if_neg hi0,he];exact h

#print axioms state_reconstruct
#print axioms accepted_step_generated
#print axioms genRow_exact
#print axioms accepted_source_generated
end
end D2610
