import LocateCore3372
import BlockBound3372
namespace ATG.PAResearch.D3380
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372
set_option maxRecDepth 15000
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

theorem coreSplit3380(i:Fin 86):
    ∃post,coreBlocks3356=coreBlocks3356.take i.val++predictedSize3372 i.val::post:=by
  obtain ⟨hi,hh⟩:=List.getElem?_eq_some_iff.mp (coreTagTable3372 i).1
  refine ⟨coreBlocks3356.drop (i.val+1),?_⟩
  have hdrop:=List.drop_eq_getElem_cons (l:=coreBlocks3356) hi
  rw [hh] at hdrop
  rw [←hdrop,List.take_append_drop]

include P in
theorem tagUnique3380(q x k l:A.α)(i j:Fin 86)
    (hi:x=A.add (affineI3356 A P (predictedOff3372 i.val) q) k)
    (hj:x=A.add (affineI3356 A P (predictedOff3372 j.val) q) l)
    (hk:ltP A k (affineI3356 A P (predictedSize3372 i.val) q))
    (hl:ltP A l (affineI3356 A P (predictedSize3372 j.val) q)):
    i=j∧k=l:=by
  obtain ⟨post,hp⟩:=coreSplit3380 i
  obtain ⟨post',hp'⟩:=coreSplit3380 j
  rw [←(coreTagTable3372 i).2] at hi
  rw [←(coreTagTable3372 j).2] at hj
  obtain ⟨hpre,_,hkl⟩:=locatedUnique3372 A P q x coreBlocks3356 _ _ _ _ _ _ k l hp hp' hi hj hk hl
  have hlen:=congrArg List.length hpre
  have hc:coreBlocks3356.length=86:=by decide
  simp only [List.length_take,hc,Nat.min_eq_left (Nat.le_of_lt i.isLt),Nat.min_eq_left (Nat.le_of_lt j.isLt)] at hlen
  exact ⟨Fin.ext hlen,hkl⟩

include P in
theorem numLt3380(n m:Nat)(h:n<m):ltP A (num M n) (num M m):=by
  have he:m=Nat.succ (m-1):=by omega
  rw [he,numSucc2973 A P]
  exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))

-- Given a valid old-block provenance and finite slot, the encoded
-- local offset really lies in that exact affine block in every PA
-- model (reverse of D3372 decodeOldSlot).
include P in
theorem oldLocalBound3380(q p:A.α)(i:Fin 27)(slot:Nat)
    (hs:slot<slotCount3364 i.val)
    (hp:if i.val==0 || i.val==6 then p=A.zero
       else if i.val<14 then ltP A p q else ltP A p (A.mul (num M 972) q)):
    ltP A (A.add (A.mul (num M (slotRad3364 i.val)) p) (num M slot))
      (affineI3356 A P (phaseProfile3372 i.val) q):=by
  by_cases hic:i.val=0∨i.val=6
  · rcases hic with h|h
    · have hp':p=A.zero:=by simpa [h] using hp
      have hrad:slotRad3364 i.val=0:=by simp [h,slotRad3364]
      have hprof:phaseProfile3372 i.val=(0,17):=by simp [phaseProfile3372,h,slotCount3364]
      have hs':slot<17:=by simpa [slotCount3364,h] using hs
      rw [hprof,hrad,hp']
      change ltP A (A.add (A.mul A.zero A.zero) (num M slot)) (A.add (A.mul A.zero q) (num M 17))
      rw [zero_mul A C,zero_add A C,zero_mul A C,zero_add A C]
      exact numLt3380 A P _ _ hs'
    · have hp':p=A.zero:=by simpa [h] using hp
      have hrad:slotRad3364 i.val=0:=by simp [h,slotRad3364]
      have hprof:phaseProfile3372 i.val=(0,1):=by simp [phaseProfile3372,h,slotCount3364]
      have hs':slot<1:=by simpa [slotCount3364,h] using hs
      rw [hprof,hrad,hp']
      change ltP A (A.add (A.mul A.zero A.zero) (num M slot)) (A.add (A.mul A.zero q) (num M 1))
      rw [zero_mul A C,zero_add A C,zero_mul A C,zero_add A C]
      exact numLt3380 A P _ _ hs'
  · have h0:i.val≠0:=fun h=>hic (Or.inl h)
    have h6:i.val≠6:=fun h=>hic (Or.inr h)
    have hs':slot<slotRad3364 i.val:=by simpa [slotCount3364,h0,h6] using hs
    have hlt:=numLt3380 A P _ _ hs'
    by_cases hread:i.val<14
    · have hp':ltP A p q:=by simpa [h0,h6,hread] using hp
      have hprof:phaseProfile3372 i.val=(slotRad3364 i.val,0):=by simp [phaseProfile3372,h0,h6,hread]
      rw [hprof]
      change ltP A (A.add (A.mul (num M (slotRad3364 i.val)) p) (num M slot))
        (A.add (A.mul (num M (slotRad3364 i.val)) q) A.zero)
      rw [(C).add0]
      have hh:=rowAddrBound2965 A P A.zero (num M (slotRad3364 i.val)) q p (num M slot) hp' hlt
      unfold rowAddr2965 at hh
      rw [zero_add A C,zero_add A C,mul_comm A C p _,mul_comm A C q _] at hh
      exact hh
    · have hp':ltP A p (A.mul (num M 972) q):=by simpa [h0,h6,hread] using hp
      have hprof:phaseProfile3372 i.val=(slotRad3364 i.val*972,0):=by simp [phaseProfile3372,h0,h6,hread]
      rw [hprof]
      change ltP A (A.add (A.mul (num M (slotRad3364 i.val)) p) (num M slot))
        (A.add (A.mul (num M (slotRad3364 i.val*972)) q) A.zero)
      rw [(C).add0,numMul2981 A P,mul_assoc A C]
      have hh:=rowAddrBound2965 A P A.zero (num M (slotRad3364 i.val)) (A.mul (num M 972) q) p (num M slot) hp' hlt
      unfold rowAddr2965 at hh
      rw [zero_add A C,zero_add A C,mul_comm A C p _,mul_comm A C (A.mul (num M 972) q) _] at hh
      exact hh

-- Within a fixed old phase, the actual arithmetic local radix
-- expression uniquely determines both provenance and exterior slot.
include P in
theorem oldLocalUnique3380(q p p':A.α)(i:Fin 27)(s s':Nat)
    (hs:s<slotCount3364 i.val)(hs':s'<slotCount3364 i.val)
    (hp:if i.val==0 || i.val==6 then p=A.zero
       else if i.val<14 then ltP A p q else ltP A p (A.mul (num M 972) q))
    (hp':if i.val==0 || i.val==6 then p'=A.zero
       else if i.val<14 then ltP A p' q else ltP A p' (A.mul (num M 972) q))
    (he:A.add (A.mul (num M (slotRad3364 i.val)) p) (num M s)=
        A.add (A.mul (num M (slotRad3364 i.val)) p') (num M s')):
    p=p'∧s=s':=by
  by_cases hic:i.val=0∨i.val=6
  · have hrad:slotRad3364 i.val=0:=by rcases hic with h|h <;> simp [h,slotRad3364]
    have hzero:(i.val==0 || i.val==6)=true:=by rcases hic with h|h <;> simp [h]
    have hp0:p=A.zero:=by simpa [hzero] using hp
    have hp0':p'=A.zero:=by simpa [hzero] using hp'
    rw [hrad,hp0,hp0'] at he
    change A.add (A.mul A.zero A.zero) (num M s)=A.add (A.mul A.zero A.zero) (num M s') at he
    rw [zero_mul A C,zero_add A C,zero_add A C] at he
    exact ⟨hp0.trans hp0'.symm,numInj2981 A P he⟩
  · have h0:i.val≠0:=fun h=>hic (Or.inl h)
    have h6:i.val≠6:=fun h=>hic (Or.inr h)
    have hs0:s<slotRad3364 i.val:=by simpa [slotCount3364,h0,h6] using hs
    have hs1:s'<slotRad3364 i.val:=by simpa [slotCount3364,h0,h6] using hs'
    have hh:=div_unique A C _ (num M (slotRad3364 i.val)) p (num M s) p' (num M s')
      ⟨rfl,numLt3380 A P _ _ hs0⟩ ⟨he,numLt3380 A P _ _ hs1⟩
    exact ⟨hh.1,numInj2981 A P hh.2⟩

#print axioms coreSplit3380
#print axioms tagUnique3380
#print axioms numLt3380
#print axioms oldLocalBound3380
#print axioms oldLocalUnique3380
end ATG.PAResearch.D3380
