import PaperIVSeries1084GeneratedFields

namespace ATG.PaperIVSeries1084
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1078 ATG.PaperIVSeries1079
open ATG.PaperIVSeries1082 ATG.PaperIVSeries1083
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem clip_of_min (cap raw dst:Nat)(h:dst=min cap raw):clipNumeric cap raw dst:=by
 unfold clipNumeric
 by_cases hh:raw<cap
 · exact Or.inl ⟨hh,h.trans (min_eq_right hh.le)⟩
 · exact Or.inr ⟨hh,h.trans (min_eq_left (by omega))⟩

theorem actual_pow_numeric (l n i:Nat)(outer:Bool)(hn:n<2^l)(hi:i<(checkerWitness n).length):
 PowNumeric (refH l) (F l n) i outer:=by
 obtain ⟨hp,hq,hinner,houter,hc,_,_,_,_,_,_,_,_,_,_⟩:=stage_fields l n i hi
 obtain ⟨hH,hstart,hvalue,hrows⟩:=generated_powGrid l n i outer hn hi
 have hcap:=cap_pos_ten n i hi
 obtain ⟨hf0,_,_,hf3,_,_⟩:=power_fields l n i 0 outer hi hH
 unfold PowNumeric
 dsimp only at *
 refine ⟨?_,?_,?_⟩
 · cases outer
   · simp only [hf0,hstart,Bool.false_eq_true,if_false,hq]
   · simp only [hf0,hstart,if_true,hinner]
 · cases outer
   · simp only [hf3,hvalue,Bool.false_eq_true,if_false,hinner]
   · simp only [hf3,hvalue,if_true,houter]
 · intro j hj
   obtain ⟨he,hchild,hsq,hval,hrawS,hrawT⟩:=power_fields l n i j outer hi hj
   dsimp only at he hchild hsq hval hrawS hrawT
   rw [he,hchild,hsq,hval,hrawS,hrawT,hc]
   have hrow:=hrows j hj
   by_cases hz:(P n i j outer).exponent=0
   · rw [if_pos hz] at hrow
     simp only [min_eq_right (by omega : 1≤cap n (W n i).row.q)] at hrow
     exact ⟨fun _=>hrow,fun h=>False.elim (h hz)⟩
   · rw [if_neg hz] at hrow
     obtain ⟨hj',he',hchild',hsq',hv'⟩:=hrow
     obtain ⟨hnext,_,_,hnextval,_,_⟩:=power_fields l n i (j+1) outer hi hj'
     refine ⟨fun h=>False.elim (hz h),fun _=>?_⟩
     dsimp only at hnext hnextval
     rw [hnext,hnextval]
     refine ⟨hj',he',hchild',rfl,clip_of_min _ _ _ hsq',rfl,?_,?_⟩
     · intro h
       rw [hv',if_pos h]
     · intro h
       rw [hv',if_neg h,min_eq_right hcap]
       exact clip_of_min _ _ _ rfl

theorem actual_reference_numeric (l n:Nat)(hn:n<2^l):
 ReferenceNumeric n (checkerWitness n).length (refH l) (checkerBit n) (F l n):=by
 obtain ⟨ht,hp0,hq0,_⟩:=traceLog_indices _ _ _ _ _ (checker_witness_valid n)
 obtain ⟨h0,h1,h2,_,_,_,_,hb⟩:=global_fields l n
 obtain ⟨hp,hq,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=stage_fields l n 0 ht
 refine ⟨ht,by unfold refH;omega,h0,by omega,by omega,hb,hp.trans hp0,hq.trans hq0,?_⟩
 intro i hi
 obtain ⟨hp',hq',hinner,houter,hcap,hraw,hratio,hrem,hprod,hpN,hpN1,hqN,hqN1,hrN,hrN1⟩:=stage_fields l n i hi
 obtain ⟨hv,hstep,hfinal⟩:=actual_stage_info n i hi
 have hten:=cap_pos_ten n i hi
 have hsched:=actual_stage_schedule n i hi
 have hqpos:0<(W n i).row.q:=by unfold W;rw [hsched.2];exact ultra_den_pos _
 unfold StageNumeric
 dsimp only [W] at *
 rw [hp',hq',houter,hcap,hraw,hratio,hrem,hprod,hpN,hpN1,hqN,hqN1,hrN,hrN1,h0,h1,h2,hb]
 refine ⟨rfl,rfl,hten,hqpos,actual_pow_numeric _ _ _ _ hn hi,actual_pow_numeric _ _ _ _ hn hi,?_,?_⟩
 · intro hj
   obtain ⟨hfail,hpn,hqn⟩:=hstep hj
   obtain ⟨hpNext,hqNext,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=stage_fields l n (i+1) hj
   have hh: (W n i).row.outer≤cap n (W n i).row.q:=by
     unfold W
     have h:=validPow_sound _ _ _ _ _ hv.2.2.2
     rw [h];exact capPow_bounded _ _ _
   have hf:(W n i).row.outer≠cap n (W n i).row.q:=by
     intro he
     unfold passed at hfail
     unfold W at he
     rw [he] at hfail
     simp at hfail
   have hlt: (W n i).row.outer<cap n (W n i).row.q:=lt_of_le_of_ne hh hf
   have hR:(W n i).row.outer%(W n i).row.q=0:=by
     have hrow:=valid_stage_sound n (W n i).row.p (W n i).row.q (W n i) hv
     have hfail':passed n (stageRow n (W n i).row.p (W n i).row.q)=false:=hrow▸hfail
     have houter':(W n i).row.outer=ultraDen (i+1):=by
       rw [hrow]
       unfold W;rw [hsched.1,hsched.2]
       exact stage_failed_outer _ _ _ (by rwa [←hsched.1,←hsched.2])
     unfold W at houter' ⊢
     rw [houter',hsched.2,ultra_den_step]
     exact Nat.mul_mod_right _ _
   dsimp only [W] at hpNext hqNext
   rw [hpNext,hqNext]
   exact ⟨hlt,rfl,rfl,hR,rfl,hpn,hqn⟩
 · intro hj
   obtain ⟨hpass,hb'⟩:=hfinal hj
   have he:(W n i).row.outer=cap n (W n i).row.q:=by
     exact of_decide_eq_true hpass
   refine ⟨he,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
   rw [hb',ratWord]
   change (n+1)*((checkerWitness n).getD i defaultStage).row.p/((checkerWitness n).getD i defaultStage).row.q = _
   have hnle:n*(W n i).row.p≤(n+1)*(W n i).row.p:=Nat.mul_le_mul_right _ (by omega)
   have hdiv:=Nat.div_le_div_right (c:=(W n i).row.q) hnle
   unfold W at hdiv
   omega

#print axioms clip_of_min
#print axioms actual_pow_numeric
#print axioms actual_reference_numeric
end ATG.PaperIVSeries1084
