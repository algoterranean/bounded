import OwnerApps3109
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3

-- Finite phase label with actual arithmetic row and input offsets.
include P in
theorem phaseTag3109(p s h row r0 h0 b0 p0 d1 d2:A.α):
    phaseGraph3101 A p s h row r0 h0 b0 p0 d1 d2↔
      ∃k:Nat,k<3∧row=A.add r0 (num M k)∧h=A.add h0 (num M k)∧
        s=(if k=0 then b0 else if k=1 then A.add b0 d1 else A.add b0 d2)∧p=p0:=by
  have h0' (z:A.α):A.add z (num M 0)=z:=(C).add0 _
  have h1' (z:A.α):A.add z (num M 1)=A.succ z:=by rw [show num M 1=oneA A from zero_add A C _,add_one A C]
  have h2' (z:A.α):A.add z (num M 2)=A.succ (A.succ z):=by
    rw [show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
  constructor
  · rintro (⟨hr,hh,hs,hp⟩|⟨hr,hh,hs,hp⟩|⟨hr,hh,hs,hp⟩)
    · exact ⟨0,by decide,hr.trans (h0' _).symm,hh.trans (h0' _).symm,hs,hp⟩
    · exact ⟨1,by decide,hr.trans (h1' _).symm,hh.trans (h1' _).symm,hs,hp⟩
    · exact ⟨2,by decide,hr.trans (h2' _).symm,hh.trans (h2' _).symm,hs,hp⟩
  · rintro ⟨k,hk,hr,hh,hs,hp⟩
    have h:k=0∨k=1∨k=2:=by omega
    rcases h with rfl|rfl|rfl
    · exact Or.inl ⟨hr.trans (h0' _),hh.trans (h0' _),hs,hp⟩
    · exact Or.inr (Or.inl ⟨hr.trans (h1' _),hh.trans (h1' _),hs,hp⟩)
    · exact Or.inr (Or.inr ⟨hr.trans (h2' _),hh.trans (h2' _),hs,hp⟩)

include P in
theorem phaseBounds3109(p s h row r0 h0 b0 p0 d1 d2:A.α)
    (g:phaseGraph3101 A p s h row r0 h0 b0 p0 d1 d2):
    leP A r0 row∧ltP A row (A.add r0 three):=by
  obtain ⟨k,hk,hr,_,_,_⟩:=(phaseTag3109 A P p s h row r0 h0 b0 p0 d1 d2).mp g
  rw [hr]
  refine ⟨add_ge_left A _ _,add_lt_mono_left A C _ _ r0 ?_⟩
  rw [numSucc2973 A P 2]
  exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))

include P in
theorem phaseUnique3109(p s h p' s' h' row r0 h0 b0 p0 d1 d2:A.α)
    (g:phaseGraph3101 A p s h row r0 h0 b0 p0 d1 d2)
    (g':phaseGraph3101 A p' s' h' row r0 h0 b0 p0 d1 d2):
    p=p'∧s=s'∧h=h':=by
  obtain ⟨k,_,hr,hh,hs,hp⟩:=(phaseTag3109 A P p s h row r0 h0 b0 p0 d1 d2).mp g
  obtain ⟨k',_,hr',hh',hs',hp'⟩:=(phaseTag3109 A P p' s' h' row r0 h0 b0 p0 d1 d2).mp g'
  have he:k=k':=numInj2981 A P (add_cancel_left A C _ _ _ (hr.symm.trans hr'))
  subst k'
  exact ⟨hp.trans hp'.symm,hs.trans hs'.symm,hh.trans hh'.symm⟩

include P in
theorem phaseCover3109(row r0 h0 b0 p0 d1 d2:A.α)
    (hlo:leP A r0 row)(hhi:ltP A row (A.add r0 three)):
    ∃p s h,phaseGraph3101 A p s h row r0 h0 b0 p0 d1 d2:=by
  obtain ⟨z,hz⟩:=hlo
  have hzlt:ltP A z three:=add_lt_cancel_left A C _ _ r0 (hz.symm ▸ hhi)
  have hzle:leP A z (num M 2):=(lt_succ_le A C _ _).mp (by rw [←numSucc2973 A P 2];exact hzlt)
  obtain ⟨k,hk,hkz⟩:=finiteIndex2973 A P z 2 hzle
  have hr:row=A.add r0 (num M k):=hz.symm.trans (congrArg (A.add r0) hkz)
  let st:=if k=0 then b0 else if k=1 then A.add b0 d1 else A.add b0 d2
  refine ⟨p0,st,A.add h0 (num M k),?_⟩
  exact (phaseTag3109 A P _ _ _ row r0 h0 b0 p0 d1 d2).mpr ⟨k,by omega,hr,rfl,rfl,rfl⟩

#print axioms phaseTag3109
#print axioms phaseBounds3109
#print axioms phaseUnique3109
#print axioms phaseCover3109
end ATG.PAResearch.L2781
