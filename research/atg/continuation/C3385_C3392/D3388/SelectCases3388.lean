import ShapeCase3380
namespace ATG.PAResearch.D3388
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380
open Arithmetic (feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

-- Exact disjunction of the original literal row cases. The enormous
-- literal disjunction is kept opaque during semantic assembly.
def RowCases3388(η:A.Env):Prop:=
      (∃side,side<3∧∃phase,phase<27∧∃slot,slot<slotCount3364 phase∧
        ∃w,w<3∧∃v,v<3∧feval E η (oldRowCase3364 side phase slot w v))∨
      (∃mv,(mv=0∨mv=2)∧∃w,w<3∧∃v,v<3∧feval E η (arrivalRowCase3364 mv w v))∨
      (∃phase,phase<2∧∃side,side<3∧∃sg,sg<2∧∃w,w<3∧∃v,v<3∧feval E η (cleanupRowCase3364 phase side sg w v))∨
      (∃sg,sg<2∧∃w,w<3∧∃v,v<3∧feval E η (cleanupRowCase3364 2 0 sg w v))

-- Forward and reverse semantic assembly split into isolated modules
-- to prevent giant-formula definally-equal checking.
def Selected3388(ρ:A.Env)(w v:Nat):Prop:=
    ∃s:Shape3380 A.α,∃z:A.α,shapeAt3380 A P (ρ 7) (ρ 11) s∧
        destNeeded3380 A P ρ s v z∧
        feval E (openEnv3380 A ρ (paramOf3380 A s) z) (bodyFor3380 A s w v)

include P in
theorem selectOld3388(ρ:A.Env)(p z:A.α)(w v:Nat)
    (hwv:ρ 12=num M w)(hvv:ρ 13=num M v)
    (side phase slot w' v':Nat)(hs:side<3)(hph:phase<27)(hslot:slot<slotCount3364 phase)
    (hc:feval E (openEnv3380 A ρ p z) (oldRowCase3364 side phase slot w' v')):
    Selected3388 A P ρ w v:=by
  have hsem:=(oldCaseSem3380 A P (openEnv3380 A ρ p z) side phase slot w' v').mp hc
  have hew:w'=w:=numInj2981 A P (hsem.2.2.1.symm.trans hwv)
  have hev:v'=v:=numInj2981 A P (hsem.2.2.2.1.symm.trans hvv)
  subst w';subst v'
  let s:=Shape3380.old ⟨side,hs⟩ ⟨phase,hph⟩ slot p
  exact ⟨s,z,(oldShapeCase3380 A P ρ ⟨side,hs⟩ ⟨phase,hph⟩ slot p z w v hslot hwv hvv).mp hc⟩

include P in
theorem selectArrival3388(ρ:A.Env)(p z:A.α)(w v:Nat)
    (hwv:ρ 12=num M w)(hvv:ρ 13=num M v)(mv w' v':Nat)(hm:mv=0∨mv=2)
    (hc:feval E (openEnv3380 A ρ p z) (arrivalRowCase3364 mv w' v')):
    Selected3388 A P ρ w v:=by
  have hsem:=(arrivalCaseSem3380 A P (openEnv3380 A ρ p z) mv w' v').mp hc
  have hew:w'=w:=numInj2981 A P (hsem.2.2.1.symm.trans hwv)
  have hev:v'=v:=numInj2981 A P (hsem.2.2.2.1.symm.trans hvv)
  subst w';subst v'
  rcases hm with rfl|rfl
  · have hh:=(arrivalShapeCase3380 A P ρ ⟨0,by decide⟩ p z w v hwv hvv).mp hc
    exact ⟨.arrive ⟨0,by decide⟩ p,z,hh.1,trivial,hh.2⟩
  · have hh:=(arrivalShapeCase3380 A P ρ ⟨1,by decide⟩ p z w v hwv hvv).mp hc
    exact ⟨.arrive ⟨1,by decide⟩ p,z,hh.1,trivial,hh.2⟩

include P in
theorem selectClean3388(ρ:A.Env)(p z:A.α)(w v:Nat)
    (hwv:ρ 12=num M w)(hvv:ρ 13=num M v)(ph side g w' v':Nat)
    (hph:ph<2)(hs:side<3)(hg:g<2)
    (hc:feval E (openEnv3380 A ρ p z) (cleanupRowCase3364 ph side g w' v')):
    Selected3388 A P ρ w v:=by
  have hsem:=(cleanupCaseSem3380 A P (openEnv3380 A ρ p z) ph side g w' v').mp hc
  have hp:p=A.zero:=hsem.2.1
  have hew:w'=w:=numInj2981 A P (hsem.2.2.1.symm.trans hwv)
  have hev:v'=v:=numInj2981 A P (hsem.2.2.2.1.symm.trans hvv)
  subst p;subst w';subst v'
  have hh:=(cleanShapeCase3380 A P ρ ⟨ph,hph⟩ ⟨side,hs⟩ ⟨g,hg⟩ z w v hwv hvv).mp hc
  exact ⟨.clean ⟨ph,hph⟩ ⟨side,hs⟩ ⟨g,hg⟩,z,hh.1,trivial,hh.2⟩

include P in
theorem selectRew3388(ρ:A.Env)(p z:A.α)(w v:Nat)
    (hwv:ρ 12=num M w)(hvv:ρ 13=num M v)(g w' v':Nat)(hg:g<2)
    (hc:feval E (openEnv3380 A ρ p z) (cleanupRowCase3364 2 0 g w' v')):
    Selected3388 A P ρ w v:=by
  have hsem:=(cleanupCaseSem3380 A P (openEnv3380 A ρ p z) 2 0 g w' v').mp hc
  have hp:p=A.zero:=hsem.2.1
  have hew:w'=w:=numInj2981 A P (hsem.2.2.1.symm.trans hwv)
  have hev:v'=v:=numInj2981 A P (hsem.2.2.2.1.symm.trans hvv)
  subst p;subst w';subst v'
  have hh:=(qrewShapeCase3380 A P ρ ⟨g,hg⟩ z w v hwv hvv).mp hc
  exact ⟨.qrew ⟨g,hg⟩,z,hh.1,trivial,hh.2⟩

include P in
theorem selectForward3388(ρ:A.Env)(w v:Nat)(hwv:ρ 12=num M w)(hvv:ρ 13=num M v)
    (h:∃p z,RowCases3388 A P (openEnv3380 A ρ p z)):
    Selected3388 A P ρ w v:=by
  obtain ⟨p,z,h⟩:=h
  rcases h with
    ⟨s,hs,i,hi,l,hl,w',_,v',_,hc⟩|
    ⟨m,hm,w',_,v',_,hc⟩|
    ⟨i,hi,s,hs,g,hg,w',_,v',_,hc⟩|
    ⟨g,hg,w',_,v',_,hc⟩
  · exact selectOld3388 A P ρ p z w v hwv hvv s i l w' v' hs hi hl hc
  · exact selectArrival3388 A P ρ p z w v hwv hvv m w' v' hm hc
  · exact selectClean3388 A P ρ p z w v hwv hvv i s g w' v' hi hs hg hc
  · exact selectRew3388 A P ρ p z w v hwv hvv g w' v' hg hc

include P in
theorem selectReverse3388(ρ:A.Env)(w v:Nat)(hw:w<3)(hv:v<3)(hwv:ρ 12=num M w)(hvv:ρ 13=num M v)
    (h:Selected3388 A P ρ w v):
    ∃p z,RowCases3388 A P (openEnv3380 A ρ p z):=by
  obtain ⟨s,z,hs,hz,hb⟩:=h
  refine ⟨paramOf3380 A s,z,?_⟩
  cases s with
  | old side phase slot p=>
    exact Or.inl ⟨side.val,side.isLt,phase.val,phase.isLt,slot,hs.1.1,w,hw,v,hv,
      (oldShapeCase3380 A P ρ side phase slot p z w v hs.1.1 hwv hvv).mpr ⟨hs,hz,hb⟩⟩
  | arrive m p=>
    have hm:2*m.val=0∨2*m.val=2:=by have h:=m.isLt;omega
    exact Or.inr (Or.inl ⟨2*m.val,hm,w,hw,v,hv,
        (arrivalShapeCase3380 A P ρ m p z w v hwv hvv).mpr ⟨hs,hb⟩⟩)
  | clean ph side sg=>
    exact Or.inr (Or.inr (Or.inl ⟨ph.val,ph.isLt,side.val,side.isLt,sg.val,sg.isLt,w,hw,v,hv,
      (cleanShapeCase3380 A P ρ ph side sg z w v hwv hvv).mpr ⟨hs,hb⟩⟩))
  | qrew sg=>
    exact Or.inr (Or.inr (Or.inr ⟨sg.val,sg.isLt,w,hw,v,hv,
      (qrewShapeCase3380 A P ρ sg z w v hwv hvv).mpr ⟨hs,hb⟩⟩))

include P in
theorem selectClosed3388(ρ:A.Env)(f:DFormula)(w v:Nat)
    (hm:∀η:A.Env,feval E η f↔RowCases3388 A P η)
    (hw:w<3)(hv:v<3)(hwv:ρ 12=num M w)(hvv:ρ 13=num M v):
    feval E ρ (closeFormula3364 f)↔Selected3388 A P ρ w v:=by
  rw [openedLiteral3380 A P ρ f]
  constructor
  · rintro ⟨p,z,h⟩
    exact selectForward3388 A P ρ w v hwv hvv ⟨p,z,(hm _).mp h⟩
  · intro h
    obtain ⟨p,z,h⟩:=selectReverse3388 A P ρ w v hw hv hwv hvv h
    exact ⟨p,z,(hm _).mpr h⟩

#print axioms selectOld3388
#print axioms selectArrival3388
#print axioms selectClean3388
#print axioms selectRew3388
#print axioms selectForward3388
#print axioms selectReverse3388
#print axioms selectClosed3388
end ATG.PAResearch.D3388
