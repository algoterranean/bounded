import PaperIPumpingLargerOrder1075
import PaperIPumpingRepeatLabel1075
namespace ATG.PaperIPumpingLarger1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBareLaws ATGPaperIIICNBarePow
open ATG.PaperIPumpingNumericCode1074 ATG.PaperIPumpingRepeatLabel1075
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (H : ATG.PaperIPumpingModelParse1073.Check M q n N P W T B)
include H

theorem pumping_pair (HT:PowerTotal M S) (cap : M.Num) (hCap:Rel M cnExp S q cap)
    (hn:M.le (M.add cap cap) n) :
    ∃ D R : M.Str,∃ t i j u v a du dv : M.Num,
      RunI M N M.zero (M.add N q) D D R (fun _=>False)∧LargerRun M q n N (M.add N q) P R∧
      M.le (M.add t q) (M.add N q)∧M.le i q∧M.le j q∧strict M i j∧
      At M q n N P R (M.add t i) u du∧At M q n N P R (M.add t j) v dv∧strict M u v∧
      Label M (ATG.PaperIPumpingModelParse1073.capM M q n N) P u a∧
      Label M (ATG.PaperIPumpingModelParse1073.capM M q n N) P v a∧
      strict M dv du∧M.le du (M.add cap cap) := by
  let h:=M.add N q
  obtain ⟨D,R,hRun,L⟩:=larger_run_exists F HV S H (power_total_run M HV S HT) h
  have hCapPos:= (cn_graphLaws M HV S).pos _ _ hCap
  have hp:M.le M.one (M.add cap cap):=le_trans F HV S _ _ _ (one_le_positive F HV S cap hCapPos) (F.B8 _ _)
  obtain ⟨t,ht,⟨z,c,hZ,hC⟩,hMin⟩:=first_small F HV S H L hp (F.B8 _ _)
  have hHorizon:M.le (M.add t q) h:=add_le_add_right F HV S _ _ _ ht
  have htH:M.le t h:=le_trans F HV S _ _ _ ht (F.B8 _ _)
  have hFirst:∀ j d,At M q n N P R t j d→strict M cap d :=
    fun _ _ hA=>first_small_above_half F HV H L htH hA hCapPos hn hMin
  have hCap':Rel M cnExp (pairEnv R P) q cap:=(rel_env M cnExp cnExp_scoped _ _ _ _).mp hCap
  have hInternal:=internal_power_range F HV H L hHorizon hCap' (power_total_env M S (pairEnv R P) HT) hFirst
  have hOrder:=ordered_range F HV H L hHorizon hInternal
  have hIncrease:∀ i j u v,M.le i q→M.le j q→strict M i j→strict M u N→strict M v N→
      row M N (M.add t i) u R→ row M N (M.add t j) v R→strict M u v := by
    intro i j u v hi hj hij hu hv hU hV
    obtain ⟨du,_,_,hDU⟩:=span_len_exists F HV S H hu
    obtain ⟨dv,_,_,hDV⟩:=span_len_exists F HV S H hv
    exact ((hOrder _ _ _ _ _ _ hj hij.1 ⟨hu,hU,hDU⟩ ⟨hv,hV,hDV⟩).2.2 hij).1
  obtain ⟨i,j,u,v,a,hi,hj,hij,hu,hv,huv,ha,hU,hV,hLU,hLV⟩:=
    repeat_label_select M HV S q n N t h M.zero P W T B D R H hRun hHorizon
      (run_implies_php F HV S (power_total_run M HV S HT)) hIncrease
  obtain ⟨du,_,_,hDU⟩:=span_len_exists F HV S H hu
  obtain ⟨dv,_,_,hDV⟩:=span_len_exists F HV S H hv
  have hAU:At M q n N P R (M.add t i) u du:=⟨hu,hU,hDU⟩
  have hAV:At M q n N P R (M.add t j) v dv:=⟨hv,hV,hDV⟩
  have hLt:=((hOrder _ _ _ _ _ _ hj hij.1 hAU hAV).2.2 hij).2
  have hZ':At M q n N P R (M.add t M.zero) z c:=by rw [F.B3];exact hZ
  have hDuC: M.le du c:=(hOrder _ _ _ _ _ _ hi (F.B9 _) hZ' hAU).2.1
  exact ⟨D,R,t,i,j,u,v,a,du,dv,hRun,L,hHorizon,hi,hj,hij,hAU,hAV,huv,hLU,hLV,hLt,
    le_trans F HV S _ _ _ hDuC hC⟩

#print axioms pumping_pair
end
end ATG.PaperIPumpingLarger1075
