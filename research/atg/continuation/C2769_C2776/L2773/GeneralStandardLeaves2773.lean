import GeneralLeaves2773
namespace ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2669 ATG.PAResearch.L2709
set_option maxHeartbeats 3000000

theorem genProp_standard (c:Nat)(h:GenPropRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨u,v,⟨u',hu⟩,⟨v',hv⟩,hc⟩:=h
  obtain ⟨a,ha,_⟩:=depthForm_standard .zero .zero 0 u u' hu
  obtain ⟨b,hb,_⟩:=depthForm_standard .zero .zero 0 v v' hv
  rw [←ha,←hb] at hc
  have hm:propProofLeavesM StandardNat (gnumDF a) (gnumDF b)=(propProofFormulas a b).map gnumDF:=rfl
  rw [hm] at hc
  obtain ⟨f,hf,he⟩:=List.mem_map.mp hc
  exact ⟨f,he,propProofFormulas_proven a b f hf⟩

theorem genQuant_standard (c:Nat)(h:GenQuantRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨w,u,v,hw,hs,hc⟩:=h
  obtain ⟨t,ht,⟨hcl⟩⟩:=guard_standard_closed w hw
  rw [←ht] at hs
  obtain ⟨f,hf,hi⟩:=depthForm_standard t hcl 0 u v hs
  have hi':gnumDF (instAny f t)=v:=hi
  simp only [genQuantCodesM,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with (hc|hc)|hc
  · rw [←hf,←hi'] at hc
    have hm:quantLeavesM StandardNat (gnumDF f) (gnumDF (instAny f t))=(quantFormulas f t).map gnumDF:=rfl
    rw [hm] at hc
    obtain ⟨g,hg,he⟩:=List.mem_map.mp hc
    exact ⟨g,he,quantFormulas_proven f t g hg⟩
  · simp only [boundedLeavesM,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with he|he
    · refine ⟨dallBelow .zero f,?_,actual_bound_base f⟩
      rw [he,←hf];exact (boundedAll_standard .zero f .zero).symm
    · refine ⟨.imp (dallBelow t f) (.imp (instAny f t) (dallBelow (.succ t) f)),?_,actual_bound_step f t⟩
      rw [←impM_std,←impM_std,he,←ht,←hf,←hi',←boundedAll_standard t f hcl,←boundedAll_standard (.succ t) f (.succ hcl)]
      rfl
  · refine ⟨.imp (dallBelow t (.neg f)) (.neg (dexBelow t f)),?_,actual_bounded_dual f t⟩
    rw [←impM_std,hc,←ht,←hf,←boundedAll_standard t (.neg f) hcl,←boundedNegEx_standard t f hcl]
    rfl

theorem genWitness_standard (c:Nat)(h:GenWitnessRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨u,v,f,g,hu,hv,hs,hc⟩:=h
  obtain ⟨w,hw,⟨hclw⟩⟩:=guard_standard_closed u hu
  obtain ⟨t,ht,⟨hclt⟩⟩:=guard_standard_closed v hv
  rw [←hw] at hs
  obtain ⟨p,hp,hi⟩:=depthForm_standard w hclw 0 f g hs
  have hi':gnumDF (instAny p w)=g:=hi
  simp only [witnessLeavesM,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with he|he
  · refine ⟨.imp (dlt w t) (.imp (instAny p w) (dexBelow t p)),?_,actual_bounded_exists_intro p t w⟩
    rw [←impM_std,←impM_std,he,←hw,←ht,←hp,←hi',ltClosed_standard w t hclw hclt,boundedEx_standard t p hclt]
  · refine ⟨.imp (dlt w t) (.imp (.neg (instAny p w)) (.neg (dallBelow t p))),?_,actual_bounded_forall_false p t w⟩
    rw [←impM_std,←impM_std,he,←hw,←ht,←hp,←hi',ltClosed_standard w t hclw hclt,boundedAll_standard t p hclt]
    rfl

theorem generalLeaf_standard (c:Nat)(h:GeneralLeafRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  rcases h with h|h|h
  · exact genProp_standard c h
  · exact genQuant_standard c h
  · exact genWitness_standard c h

#print axioms genProp_standard
#print axioms genQuant_standard
#print axioms genWitness_standard
#print axioms generalLeaf_standard
end ATG.PAResearch.L2773
