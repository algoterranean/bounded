import Dispatcher3364
namespace ATG.PAResearch.D3372
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem finiteLt3372(x:A.α)(n:Nat)(h:ltP A x (num M n)):
    ∃i:Nat,i<n∧x=num M i:=by
  cases n with
  | zero=>exact False.elim (not_lt_zero A C _ h)
  | succ n=>
    rw [numSucc2973 A P n] at h
    obtain ⟨i,hi,he⟩:=finiteIndex2973 A P x n ((lt_succ_le A C _ _).mp h)
    exact ⟨i,by omega,he⟩

include P in
theorem boundedRadix3372(x bound:A.α)(rad:Nat)(hr:0<rad)
    (hx:ltP A x (A.mul (num M rad) bound)):
    ∃p slot,ltP A p bound∧slot<rad∧
      x=A.add (A.mul (num M rad) p) (num M slot)∧
      ∀p' slot',slot'<rad→x=A.add (A.mul (num M rad) p') (num M slot')→p'=p∧slot'=slot:=by
  obtain ⟨p,z,hd,hu⟩:=radixTotal3356 A P x rad hr
  obtain ⟨slot,hs,he⟩:=finiteLt3372 A P z rad hd.2
  have hp:ltP A p bound:=by
    by_contra hn
    have hle:=not_lt_le A C _ _ hn
    have hm:=mul_mono_left A C _ _ (num M rad) hle
    have hb:leP A (A.mul (num M rad) p) x:=(div_bound A C _ _ _ _ hd).1
    exact (lt_not_le A C _ _ hx) (le_trans A C _ _ _ hm hb)
  refine ⟨p,slot,hp,hs,hd.1.trans (congrArg (A.add (A.mul (num M rad) p)) he),?_⟩
  intro p' slot' hs' he'
  have hlt:ltP A (num M slot') (num M rad):=by
    have h0:rad=Nat.succ (rad-1):=by omega
    rw [h0,numSucc2973 A P]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  obtain ⟨hp',hz'⟩:=hu p' (num M slot') ⟨he',hlt⟩
  exact ⟨hp',numInj2981 A P (hz'.trans he)⟩

-- Finite fact about EXACT oldBlocks and slotRad tables from D3356/64.
def phaseProfile3372(i:Nat):Aff3356:=
  if i==0 || i==6 then (0,slotCount3364 i)
  else (slotRad3364 i*(if i<14 then 1 else 972),0)

theorem actualProfile3372 : ∀i:Fin 27,
    oldBlocks3356[i.val]?=some (phaseProfile3372 i.val):=by decide

theorem actualRadPos3372 : ∀i:Fin 27,i.val≠0→i.val≠6→0<slotRad3364 i.val:=by decide

-- Decoded block offset includes a finite external slot and one
-- arbitrary internal source-state/row ordinal. Unique p/slot above;
-- these ranges are exact for both read and write phase populations.
include P in
theorem decodeOldSlot3372(q x:A.α)(i:Fin 27)
    (hx:ltP A x (affineI3356 A P (phaseProfile3372 i.val) q)):
    ∃p slot,slot<slotCount3364 i.val∧
      x=A.add (A.mul (num M (slotRad3364 i.val)) p) (num M slot)∧
      (if i.val==0 || i.val==6 then p=A.zero
       else if i.val<14 then ltP A p q else ltP A p (A.mul (num M 972) q)):=by
  by_cases hic:i.val=0∨i.val=6
  · rcases hic with h|h
    · have hprof:phaseProfile3372 i.val=(0,17):=by simp [phaseProfile3372,h,slotCount3364]
      rw [hprof] at hx
      change ltP A x (A.add (A.mul A.zero q) (num M 17)) at hx
      rw [zero_mul A C,zero_add A C] at hx
      obtain ⟨slot,hs,he⟩:=finiteLt3372 A P x 17 hx
      refine ⟨A.zero,slot,?_,?_,?_⟩
      · simpa [h,slotCount3364] using hs
      · rw [show slotRad3364 i.val=0 by simp [h,slotRad3364]]
        change x=A.add (A.mul A.zero A.zero) (num M slot)
        rw [zero_mul A C,zero_add A C];exact he
      · simp [h]
    · have hprof:phaseProfile3372 i.val=(0,1):=by simp [phaseProfile3372,h,slotCount3364]
      rw [hprof] at hx
      change ltP A x (A.add (A.mul A.zero q) (num M 1)) at hx
      rw [zero_mul A C,zero_add A C] at hx
      obtain ⟨slot,hs,he⟩:=finiteLt3372 A P x 1 hx
      refine ⟨A.zero,slot,?_,?_,?_⟩
      · simpa [h,slotCount3364] using hs
      · rw [show slotRad3364 i.val=0 by simp [h,slotRad3364]]
        change x=A.add (A.mul A.zero A.zero) (num M slot)
        rw [zero_mul A C,zero_add A C];exact he
      · simp [h]
  · have h0:i.val≠0:=fun h=>hic (Or.inl h)
    have h6:i.val≠6:=fun h=>hic (Or.inr h)
    have hpos:=actualRadPos3372 i h0 h6
    by_cases hread:i.val<14
    · have hprof:phaseProfile3372 i.val=(slotRad3364 i.val,0):=by simp [phaseProfile3372,h0,h6,hread]
      rw [hprof] at hx
      change ltP A x (A.add (A.mul (num M (slotRad3364 i.val)) q) A.zero) at hx
      rw [(C).add0] at hx
      obtain ⟨p,s,hp,hs,he,_⟩:=boundedRadix3372 A P x q (slotRad3364 i.val) hpos hx
      exact ⟨p,s,by simpa [slotCount3364,h0,h6] using hs,he,by simp [h0,h6,hread,hp]⟩
    · have hprof:phaseProfile3372 i.val=(slotRad3364 i.val*972,0):=by simp [phaseProfile3372,h0,h6,hread]
      rw [hprof] at hx
      change ltP A x (A.add (A.mul (num M (slotRad3364 i.val*972)) q) A.zero) at hx
      rw [(C).add0,numMul2981 A P,mul_assoc A C] at hx
      obtain ⟨p,s,hp,hs,he,_⟩:=boundedRadix3372 A P x (A.mul (num M 972) q) (slotRad3364 i.val) hpos hx
      exact ⟨p,s,by simpa [slotCount3364,h0,h6] using hs,he,by simp [h0,h6,hread,hp]⟩

#print axioms finiteLt3372
#print axioms boundedRadix3372
#print axioms actualProfile3372
#print axioms actualRadPos3372
#print axioms decodeOldSlot3372
end ATG.PAResearch.D3372
