import TagUnique3380
namespace ATG.PAResearch.D3380
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The exact exterior tag grammar plus actual internal provenance.
inductive Shape3380 (α:Type) where
  | old (side:Fin 3)(phase:Fin 27)(slot:Nat)(p:α)
  | arrive (mv:Fin 2)(p:α)
  | clean (phase:Fin 2)(side:Fin 3)(sign:Fin 2)
  | qrew (sign:Fin 2)

def shapeIdx3380 : Shape3380 A.α→Fin 86
  | .old s i _ _=>⟨27*s.val+i.val,by have hs:=s.isLt;have hi:=i.isLt;omega⟩
  | .arrive m _=>⟨81+m.val,by have hm:=m.isLt;omega⟩
  | .clean i _ _=>⟨83+i.val,by have hi:=i.isLt;omega⟩
  | .qrew _=>85

noncomputable def shapeLoc3380 : Shape3380 A.α→A.α
  | .old _ i s p=>A.add (A.mul (num M (slotRad3364 i.val)) p) (num M s)
  | .arrive _ p=>p
  | .clean _ s g=>num M (2*s.val+g.val)
  | .qrew g=>num M g.val

def validShape3380(q:A.α) : Shape3380 A.α→Prop
  | .old _ i s p=>s<slotCount3364 i.val∧
      (if i.val==0 || i.val==6 then p=A.zero
       else if i.val<14 then ltP A p q else ltP A p (A.mul (num M 972) q))
  | .arrive _ p=>ltP A p (affineI3356 A P (1,2) q)
  | .clean _ _ _=>True
  | .qrew _=>True

def shapeAt3380(q x:A.α)(s:Shape3380 A.α):Prop:=
  validShape3380 A P q s∧
  x=A.add (affineI3356 A P (predictedOff3372 (shapeIdx3380 A s).val) q) (shapeLoc3380 A P s)

theorem oldIdxSize3380(s:Fin 3)(i:Fin 27):
    predictedSize3372 (27*s.val+i.val)=phaseProfile3372 i.val:=by
  have hs:=s.isLt;have hi:=i.isLt
  have h:27*s.val+i.val<81:=by omega
  have hm:(27*s.val+i.val)%27=i.val:=by omega
  simp [predictedSize3372,h,hm]

theorem oldIdxOff3380(s:Fin 3)(i:Fin 27):
    predictedOff3372 (27*s.val+i.val)=addAff3356 (339477*s.val,18*s.val) (oldOff3364 i.val):=by
  have hs:=s.isLt;have hi:=i.isLt
  have h:27*s.val+i.val<81:=by omega
  have hm:(27*s.val+i.val)%27=i.val:=by omega
  have hd:(27*s.val+i.val)/27=s.val:=by omega
  simp [predictedOff3372,h,hm,hd]

include P in
theorem shapeBound3380(q:A.α)(s:Shape3380 A.α)(h:validShape3380 A P q s):
    ltP A (shapeLoc3380 A P s) (affineI3356 A P (predictedSize3372 (shapeIdx3380 A s).val) q):=by
  cases s with
  | old side phase slot p=>
    change ltP A (A.add (A.mul (num M (slotRad3364 phase.val)) p) (num M slot))
      (affineI3356 A P (predictedSize3372 (27*side.val+phase.val)) q)
    rw [oldIdxSize3380]
    exact oldLocalBound3380 A P q p phase slot h.1 h.2
  | arrive m p=>
    have hm:=m.isLt
    have he:predictedSize3372 (81+m.val)=(1,2):=by
      have h0:¬81+m.val<81:=by omega
      have h1:81+m.val<83:=by omega
      simp [predictedSize3372,h0,h1]
    change ltP A p (affineI3356 A P (predictedSize3372 (81+m.val)) q)
    rw [he];exact h
  | clean i s g=>
    have hi:=i.isLt;have hs:=s.isLt;have hg:=g.isLt
    have he:predictedSize3372 (83+i.val)=(0,6):=by
      have h0:¬83+i.val<81:=by omega
      have h1:¬83+i.val<83:=by omega
      have h2:83+i.val<85:=by omega
      simp [predictedSize3372,h0,h1,h2]
    change ltP A (num M (2*s.val+g.val)) (affineI3356 A P (predictedSize3372 (83+i.val)) q)
    rw [he]
    change ltP A _ (A.add (A.mul A.zero q) (num M 6))
    rw [zero_mul A C,zero_add A C]
    exact numLt3380 A P _ _ (by omega)
  | qrew g=>
    change ltP A (num M g.val) (A.add (A.mul A.zero q) (num M 2))
    rw [zero_mul A C,zero_add A C]
    exact numLt3380 A P _ _ g.isLt

include P in
theorem shapeExists3380(q x:A.α)
    (hx:ltP A x (affineI3356 A P (1018433,72) q)):
    ∃s:Shape3380 A.α,shapeAt3380 A P q x s:=by
  obtain ⟨i,k,he,hk⟩:=locateCore3372 A P q x hx
  have hi:=i.isLt
  by_cases hOld:i.val<81
  · let side:Fin 3:=⟨i.val/27,by omega⟩
    let phase:Fin 27:=⟨i.val%27,by omega⟩
    have hid:i.val=27*side.val+phase.val:=by dsimp [side,phase];omega
    have hsize:predictedSize3372 i.val=phaseProfile3372 phase.val:=by rw [hid,oldIdxSize3380]
    rw [hsize] at hk
    obtain ⟨p,slot,hs,hl,hp⟩:=decodeOldSlot3372 A P q k phase hk
    refine ⟨.old side phase slot p,⟨hs,hp⟩,?_⟩
    change x=A.add (affineI3356 A P (predictedOff3372 (27*side.val+phase.val)) q)
      (A.add (A.mul (num M (slotRad3364 phase.val)) p) (num M slot))
    rw [←hid,←hl];exact he
  · by_cases hArr:i.val<83
    · let mv:Fin 2:=⟨i.val-81,by omega⟩
      have hid:i.val=81+mv.val:=by dsimp [mv];omega
      have hsize:predictedSize3372 i.val=(1,2):=by simp [predictedSize3372,hOld,hArr]
      rw [hsize] at hk
      refine ⟨.arrive mv k,hk,?_⟩
      change x=A.add (affineI3356 A P (predictedOff3372 (81+mv.val)) q) k
      rw [←hid];exact he
    · by_cases hClean:i.val<85
      · have hsize:predictedSize3372 i.val=(0,6):=by simp [predictedSize3372,hOld,hArr,hClean]
        rw [hsize] at hk
        change ltP A k (A.add (A.mul A.zero q) (num M 6)) at hk
        rw [zero_mul A C,zero_add A C] at hk
        obtain ⟨n,hn,hnk⟩:=finiteLt3372 A P k 6 hk
        let ph:Fin 2:=⟨i.val-83,by omega⟩
        let side:Fin 3:=⟨n/2,by omega⟩
        let sg:Fin 2:=⟨n%2,by omega⟩
        have hid:i.val=83+ph.val:=by dsimp [ph];omega
        have hnk':n=2*side.val+sg.val:=by dsimp [side,sg];omega
        refine ⟨.clean ph side sg,trivial,?_⟩
        change x=A.add (affineI3356 A P (predictedOff3372 (83+ph.val)) q) (num M (2*side.val+sg.val))
        rw [←hid,←hnk',←hnk];exact he
      · have hid:i.val=85:=by omega
        have hs:predictedSize3372 i.val=(0,2):=by rw [hid];rfl
        rw [hs] at hk
        change ltP A k (A.add (A.mul A.zero q) (num M 2)) at hk
        rw [zero_mul A C,zero_add A C] at hk
        obtain ⟨n,hn,hnk⟩:=finiteLt3372 A P k 2 hk
        refine ⟨.qrew ⟨n,hn⟩,trivial,?_⟩
        change x=A.add (affineI3356 A P (predictedOff3372 85) q) (num M n)
        rw [←hid,←hnk];exact he

include P in
theorem shapeUnique3380(q x:A.α)(s t:Shape3380 A.α)
    (hs:shapeAt3380 A P q x s)(ht:shapeAt3380 A P q x t):s=t:=by
  obtain ⟨hi,hl⟩:=tagUnique3380 A P q x _ _ _ _ hs.2 ht.2
    (shapeBound3380 A P q s hs.1) (shapeBound3380 A P q t ht.1)
  have he:=congrArg Fin.val hi
  cases s <;> cases t <;> simp only [shapeIdx3380,shapeLoc3380] at he hl
  all_goals try omega
  · rename_i side phase slot p side' phase' slot' p'
    have hsval:=side.isLt;have hpval:=phase.isLt
    have hsval':=side'.isLt;have hpval':=phase'.isLt
    have hside:side=side':=Fin.ext (by omega)
    have hphase:phase=phase':=Fin.ext (by omega)
    subst side';subst phase'
    obtain ⟨hp,hslot⟩:=oldLocalUnique3380 A P q p p' phase slot slot' hs.1.1 ht.1.1 hs.1.2 ht.1.2 hl
    subst p';subst slot';rfl
  · rename_i m p m' p'
    have hm:m=m':=Fin.ext (by omega)
    subst m';subst p';rfl
  · rename_i i side sg i' side' sg'
    have hi':i=i':=Fin.ext (by omega)
    have he':2*side.val+sg.val=2*side'.val+sg'.val:=numInj2981 A P hl
    have hsg:=sg.isLt;have hsg':=sg'.isLt
    have hs':side=side':=Fin.ext (by omega)
    have hg:sg=sg':=Fin.ext (by omega)
    subst i';subst side';subst sg';rfl
  · rename_i g g'
    have he':g=g':=Fin.ext (numInj2981 A P hl)
    subst g';rfl

#print axioms oldIdxSize3380
#print axioms oldIdxOff3380
#print axioms shapeBound3380
#print axioms shapeExists3380
#print axioms shapeUnique3380
end ATG.PAResearch.D3380
