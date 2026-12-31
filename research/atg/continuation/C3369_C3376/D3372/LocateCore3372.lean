import DecodeSlot3372
namespace ATG.PAResearch.D3372
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

-- The fixed core block prefix and its population at a decoded
-- exterior tag number. First81 = three copies of the old finite
-- 27-block grammar, next2 arrival, then cleanup.
def predictedOff3372(i:Nat):Aff3356:=
  if i<81 then addAff3356 (339477*(i/27),18*(i/27)) (oldOff3364 (i%27))
  else if i<83 then (1018431+(i-81),54+2*(i-81))
  else if i=83 then (1018433,58)
  else if i=84 then (1018433,64)
  else (1018433,70)
def predictedSize3372(i:Nat):Aff3356:=
  if i<81 then phaseProfile3372 (i%27)
  else if i<83 then (1,2)
  else if i<85 then (0,6) else (0,2)

theorem coreTagTable3372 : ∀ i:Fin 86,
    coreBlocks3356[i.val]?=some (predictedSize3372 i.val)∧
    sumAff3356 (coreBlocks3356.take i.val)=predictedOff3372 i.val:=by decide

-- Actual all-model arithmetic location of every internal core
-- state ordinal, including arrival and cleanup, with exact
-- exterior tag number, exact affine offset, and internal local.
include P in
theorem locateCore3372(q x:A.α)
    (h:ltP A x (affineI3356 A P (1018433,72) q)):
    ∃ i:Fin 86,∃k:A.α,x=A.add (affineI3356 A P (predictedOff3372 i.val) q) k∧
      ltP A k (affineI3356 A P (predictedSize3372 i.val) q):=by
  rw [←coreSize3356] at h
  obtain ⟨pre,p,post,k,he,hex,hk⟩:=affineBlockCover3356 A P q x coreBlocks3356 h
  have hlen:pre.length<86:=by
    have hlen:=congrArg List.length he
    have hcord:coreBlocks3356.length=86:=by decide
    rw [hcord,List.length_append,List.length_cons] at hlen
    omega
  let i:Fin 86:=⟨pre.length,hlen⟩
  have hget:coreBlocks3356[i.val]?=some p:=by
    change coreBlocks3356[pre.length]?=some p
    rw [he]
    simp
  have htake:coreBlocks3356.take i.val=pre:=by
    change coreBlocks3356.take pre.length=pre
    rw [he]
    simp
  have htab:=coreTagTable3372 i
  have hep:p=predictedSize3372 i.val:=Option.some.inj (hget.symm.trans htab.1)
  have hpre:sumAff3356 pre=predictedOff3372 i.val:=by rw [←htake];exact htab.2
  exact ⟨i,k,by rw [←hpre];exact hex,by rw [←hep];exact hk⟩

-- Distinct affine blocks in a finite exterior list do not overlap,
-- and local arithmetic representation is injective within a block.
-- This lemma avoids assuming that nonstandard PA is externally Nat.
include P in
theorem locatedUnique3372(q x:A.α)(ps pre pre':List Aff3356)(p p':Aff3356)
    (post post':List Aff3356)(k k':A.α)
    (h:ps=pre++p::post)(h':ps=pre'++p'::post')
    (hx:x=A.add (affineI3356 A P (sumAff3356 pre) q) k)
    (hx':x=A.add (affineI3356 A P (sumAff3356 pre') q) k')
    (hk:ltP A k (affineI3356 A P p q))(hk':ltP A k' (affineI3356 A P p' q)):
    pre=pre'∧p=p'∧k=k':=by
  induction pre generalizing ps pre' x with
  | nil=>
    cases pre' with
    | nil=>
      simp at h h'
      have he:p=p':=(List.cons.inj (h.symm.trans h')).1
      rw [sumAff3356,affineZero3356 A P,zero_add A C] at hx hx'
      exact ⟨rfl,he,hx.symm.trans hx'⟩
    | cons a as=>
      simp at h h'
      have he:p=a:=(List.cons.inj (h.symm.trans h')).1
      rw [sumAff3356,affineZero3356 A P,zero_add A C] at hx
      rw [sumAff3356,affineAdd3356 A P,add_assoc A C] at hx'
      have hlo:leP A (affineI3356 A P a q) x:=⟨_,hx'.symm⟩
      exact False.elim ((lt_not_le A C _ _ (he ▸ (hx.symm ▸ hk))) hlo)
  | cons a as ih=>
    cases pre' with
    | nil=>
      simp at h h'
      have he:a=p':=(List.cons.inj (h.symm.trans h')).1
      rw [sumAff3356,affineZero3356 A P,zero_add A C] at hx'
      rw [sumAff3356,affineAdd3356 A P,add_assoc A C] at hx
      have hlo:leP A (affineI3356 A P a q) x:=⟨_,hx.symm⟩
      exact False.elim ((lt_not_le A C _ _ (he.symm ▸ (hx'.symm ▸ hk'))) hlo)
    | cons b bs=>
      simp at h h'
      have he:=List.cons.inj (h.symm.trans h')
      have he1:=he.1
      subst b
      rw [sumAff3356,affineAdd3356 A P,add_assoc A C] at hx hx'
      have hy:=add_cancel_left A C _ _ _ (hx.symm.trans hx')
      obtain ⟨hpre,hp,hk0⟩:=ih (A.add (affineI3356 A P (sumAff3356 as) q) k) (as++p::post) bs rfl he.2 rfl hy
      exact ⟨by rw [hpre],hp,hk0⟩

#print axioms coreTagTable3372
#print axioms locateCore3372
#print axioms locatedUnique3372
end ATG.PAResearch.D3372
