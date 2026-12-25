import PaperIIIInterpreterPartition

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
set_option linter.unusedSectionVars false

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem gate_cover (g d z x j : M.Num) (hz : strict M z d) (hx : strict M x g)
    (hj : strict M j (gateSize M g)) :
    ∃ S,SlotWell M g d S ∧ outerTag M S=2 ∧ layerTag M S=0 ∧
      row M S=z ∧ gate M S=x ∧ gateOff M g S=j := by
  obtain ⟨k,u,hu⟩ := located_complete F HV s (gateBands M g) j hj
  have htag:=located_tag F HV s _ _ _ _ hu
  change k<4 at htag
  have hk:k=0∨k=1∨k=2∨k=3:=by omega
  rcases hk with rfl|rfl|rfl|rfl
  · obtain ⟨heJ,hu⟩:=hu
    subst j
    have he:u=M.zero:=by
      rw [← nv_one F HV s] at hu
      obtain ⟨v,hv,hr⟩:=numeral_strict_exhaust F u 1 hu
      have hv':v=0:=by omega
      simpa [hv',nv] using hr
    subst u
    exact ⟨.beginGate z x,⟨hz,hx⟩,rfl,rfl,rfl,rfl,rfl⟩
  · obtain ⟨v,hej,hvu,hu⟩:=hu
    subst v
    exact ⟨.readGate z x u,⟨hz,hx,hu⟩,rfl,rfl,rfl,rfl,hej.symm⟩
  · obtain ⟨v,he,w,he',hwu,hu⟩:=hu
    subst w
    exact ⟨.rewindGate z x u,⟨hz,hx,hu⟩,rfl,rfl,rfl,rfl,by rw [he,he'];rfl⟩
  · obtain ⟨v,he,w,he',y,he'',hyu,hu⟩:=hu
    subst y
    have he0:u=M.zero:=by
      rw [← nv_one F HV s] at hu
      obtain ⟨v,hv,hr⟩:=numeral_strict_exhaust F u 1 hu
      have hv':v=0:=by omega
      simpa [hv',nv] using hr
    subst u
    exact ⟨.putGate z x,⟨hz,hx⟩,rfl,rfl,rfl,rfl,by rw [he,he',he''];rfl⟩

theorem layer_cover (g d z j : M.Num) (hz : strict M z d)
    (hj : strict M j (layerSize M g)) :
    ∃ S,SlotWell M g d S ∧ outerTag M S=2 ∧ row M S=z ∧ layerOff M g S=j := by
  obtain ⟨k,u,hu⟩:=located_complete F HV s (layerBands M g) j hj
  have ht:=located_tag F HV s _ _ _ _ hu
  change k<3 at ht
  have hk:k=0∨k=1∨k=2:=by omega
  rcases hk with rfl|rfl|rfl
  · obtain ⟨heJ,hu⟩:=hu
    subst j
    obtain ⟨x,_,v,_,H⟩:=divmod_total F HV s u (gateSize M g) (gate_positive F HV s g)
    have hu':strict M u (M.mul (gateSize M g) g):=by rw [mul_comm F HV s];exact hu
    have hx:=divmod_quotient_bound F HV s _ _ _ _ _ H hu'
    obtain ⟨S,hS,ho,hl,hr,hx',hv⟩:=gate_cover F HV s g d z x v hz hx H.2
    refine ⟨S,hS,ho,hr,?_⟩
    have hL : layerOff M g S=layerVal M g S := by
      cases S <;> simp_all [layerOff,layerTag]
    rw [hL,layerVal_gate g S hl,hx',hv]
    unfold gateAddr
    rw [mul_comm F HV s]
    exact H.1.symm
  · obtain ⟨v,he,hvu,hu⟩:=hu
    subst v
    exact ⟨.rewindDest z u,⟨hz,hu⟩,rfl,rfl,he.symm⟩
  · obtain ⟨v,he,w,he',hwu,hu⟩:=hu
    subst w
    have he0:u=M.zero:=by
      rw [← nv_one F HV s] at hu
      obtain ⟨v,hv,hr⟩:=numeral_strict_exhaust F u 1 hu
      have hv':v=0:=by omega
      simpa [hv',nv] using hr
    subst u
    exact ⟨.swap z,hz,rfl,rfl,by rw [he,he'];rfl⟩

theorem slot_cover (g d j : M.Num) (hj : strict M j (streamSize M g d)) :
    ∃ S,SlotWell M g d S ∧ slotAddr M g S=j := by
  obtain ⟨k,u,hu⟩:=located_complete F HV s (streamBands M g d) j hj
  have ht:=located_tag F HV s _ _ _ _ hu
  change k<3 at ht
  have hk:k=0∨k=1∨k=2:=by omega
  rcases hk with rfl|rfl|rfl
  · obtain ⟨heJ,hu⟩:=hu
    subst j
    exact ⟨.load u,hu,rfl⟩
  · obtain ⟨v,he,hvu,hu⟩:=hu
    subst v
    exact ⟨.rewindInit u,hu,he.symm⟩
  · obtain ⟨v,he,w,he',hwu,hu⟩:=hu
    subst w
    obtain ⟨z,_,a,_,H⟩:=divmod_total F HV s u (layerSize M g) (layer_positive F HV s g)
    have hu':strict M u (M.mul (layerSize M g) d):=by rw [mul_comm F HV s];exact hu
    have hz:=divmod_quotient_bound F HV s _ _ _ _ _ H hu'
    obtain ⟨S,hS,ho,hr,ha⟩:=layer_cover F HV s g d z a hz H.2
    refine ⟨S,hS,?_⟩
    have hs:slotAddr M g S=layerAddr M g (row M S) (layerOff M g S) := by
      cases S <;> simp_all [outerTag,slotAddr,row,layerOff,layerVal,gate,gateOff]
    rw [hs,hr,ha]
    unfold layerAddr
    rw [mul_comm F HV s z (layerSize M g),←H.1,he,he',add_assoc F HV s]

theorem slot_exact_unique (g d j : M.Num) (hj : strict M j (streamSize M g d)) :
    ∃! S,SlotWell M g d S ∧ slotAddr M g S=j := by
  obtain ⟨S,hs,he⟩:=slot_cover F HV s g d j hj
  exact ⟨S,⟨hs,he⟩,fun R hR=>slot_injective F HV s g d R S hR.1 hs (hR.2.trans he.symm)⟩

#print axioms gate_cover
#print axioms layer_cover
#print axioms slot_cover
#print axioms slot_exact_unique
end ATGPaperIIIInterpreterSchedule
