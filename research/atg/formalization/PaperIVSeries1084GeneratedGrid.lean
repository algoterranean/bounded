import PaperIVSeries1083ArenaTopology
import PaperIVSeries1083ReferenceNumeric

namespace ATG.PaperIVSeries1084
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1078 ATG.PaperIVSeries1079
open ATG.PaperIVSeries1082 ATG.PaperIVSeries1083
set_option maxHeartbeats 3000000

theorem validPow_head (C b e v:Nat)(rs:List PowRow)(h:ValidPow C b e v rs):
 0<rs.length ∧ (rs.getD 0 padPow).exponent=e ∧ (rs.getD 0 padPow).value=v:=by
 cases rs with
 | nil=>exact False.elim h
 | cons r rs=>exact ⟨by simp,h.1,h.2.1⟩

theorem validPow_grid (C b e v H:Nat)(rs:List PowRow)(hc:1≤C)
 (h:ValidPow C b e v rs)(hlen:rs.length≤H):
 PowGrid C b e v H (fun j=>rs.getD j padPow):=by
 induction rs generalizing e v H with
 | nil=>exact False.elim h
 | cons r rs ih=>
   obtain ⟨he,hv,hlocal⟩:=h
   refine ⟨by simp at hlen;omega,he,hv,?_⟩
   intro j hj
   cases j with
   | zero=>
     change if r.exponent=0 then _ else _
     by_cases hz:e=0
     · rw [he,if_pos hz]
       rw [if_pos hz] at hlocal
       exact ⟨hlocal.2.1,hlocal.2.2.1,hv.trans hlocal.2.2.2⟩
     · rw [he,if_neg hz]
       rw [if_neg hz] at hlocal
       obtain ⟨hs,hv',hnext⟩:=hlocal
       obtain ⟨hn,hh,hv''⟩:=validPow_head _ _ _ _ rs hnext
       refine ⟨by simp at hlen;omega,?_,hv''.symm,hs,?_⟩
       · simpa only [List.getD_cons_zero,List.getD_cons_succ,he] using hh
       · simpa only [List.getD_cons_zero,he] using hv.trans hv' 
   | succ j=>
     change if (rs.getD j padPow).exponent=0 then _ else _
     by_cases hz:e=0
     · rw [if_pos hz] at hlocal
       obtain ⟨hr,_,_,_⟩:=hlocal
       subst rs
       simp [padPow,min_eq_right hc]
     · rw [if_neg hz] at hlocal
       have hh:=ih (e/2) r.child (H-1) hlocal.2.2 (by simp at hlen;omega)
       have hj':j<H-1:=by omega
       have hg:=hh.2.2.2 j hj'
       by_cases hzero:(rs.getD j padPow).exponent=0
       · rw [if_pos hzero] at hg ⊢
         exact hg
       · rw [if_neg hzero] at hg ⊢
         exact ⟨by omega,hg.2⟩

theorem traceLog_indices (n p q b:Nat)(ws:List StageWitness)(h:TraceLog n p q b ws):
 0<ws.length ∧ (ws.getD 0 defaultStage).row.p=p ∧ (ws.getD 0 defaultStage).row.q=q ∧
 ∀ i<ws.length,
  let w:=ws.getD i defaultStage
  ValidStage n w.row.p w.row.q w ∧
  (i+1<ws.length→passed n w.row=false ∧
    (ws.getD (i+1) defaultStage).row.p=nextP w.row ∧
    (ws.getD (i+1) defaultStage).row.q=nextQ w.row) ∧
  (i+1=ws.length→passed n w.row=true∧b=ratWord w.row.p w.row.q n):=by
 induction ws generalizing p q with
 | nil=>exact False.elim h
 | cons w ws ih=>
   cases ws with
   | nil=>
     obtain ⟨hv,hs,hb⟩:=h
     refine ⟨by simp,hv.1,hv.2.1,?_⟩
     intro i hi
     have hi0:i=0:=by simp at hi;omega
     subst i
     refine ⟨⟨rfl,rfl,?_,?_⟩,by simp,fun _=>⟨hs,?_⟩⟩
     · simp only [List.getD_cons_zero];rw [hv.2.1];exact hv.2.2.1
     · simp only [List.getD_cons_zero];rw [hv.2.1];exact hv.2.2.2
     · simp only [List.getD_cons_zero];rw [hv.1,hv.2.1];exact hb
   | cons u us=>
     obtain ⟨hv,hf,hn⟩:=h
     obtain ⟨_,hp',hq',hh⟩:=ih (nextP w.row) (nextQ w.row) hn
     refine ⟨by simp,hv.1,hv.2.1,?_⟩
     intro i hi
     cases i with
     | zero=>
       refine ⟨⟨rfl,rfl,?_,?_⟩,fun _=>⟨hf,hp',hq'⟩,by simp⟩
       · simp only [List.getD_cons_zero];rw [hv.2.1];exact hv.2.2.1
       · simp only [List.getD_cons_zero];rw [hv.2.1];exact hv.2.2.2
     | succ i=>
       have hi':i<(u::us).length:=by simp at hi ⊢;omega
       obtain ⟨h1,h2,h3⟩:=hh i hi'
       exact ⟨h1,fun h=>h2 (by simp at h ⊢;omega),fun h=>h3 (by simp at h ⊢;omega)⟩

theorem actual_stage_info (n i:Nat)(hi:i<(checkerWitness n).length):
 let w:=(checkerWitness n).getD i defaultStage
 ValidStage n w.row.p w.row.q w ∧
 (i+1<(checkerWitness n).length→passed n w.row=false∧
    ((checkerWitness n).getD (i+1) defaultStage).row.p=nextP w.row ∧
    ((checkerWitness n).getD (i+1) defaultStage).row.q=nextQ w.row)∧
 (i+1=(checkerWitness n).length→passed n w.row=true∧checkerBit n=ratWord w.row.p w.row.q n):=
 (traceLog_indices _ _ _ _ _ (checker_witness_valid n)).2.2.2 i hi

theorem actual_stage_schedule (n i:Nat)(hi:i<(checkerWitness n).length):
 let w:=(checkerWitness n).getD i defaultStage
 w.row.p=ultraNum i∧w.row.q=ultraDen i:=by
 induction i with
 | zero=>
   exact ⟨(traceLog_indices _ _ _ _ _ (checker_witness_valid n)).2.1,
    (traceLog_indices _ _ _ _ _ (checker_witness_valid n)).2.2.1⟩
 | succ i ih=>
   obtain ⟨hp,hq⟩:=ih (by omega)
   obtain ⟨hv,hn,_⟩:=actual_stage_info n i (by omega)
   obtain ⟨hf,hp',hq'⟩:=hn hi
   let w:=(checkerWitness n).getD i defaultStage
   have hr:=valid_stage_sound n w.row.p w.row.q w hv
   rw [hr,hp,hq] at hf hp' hq'
   have he:=stage_failed_schedule n i hf
   exact ⟨hp'.trans he.1,hq'.trans he.2⟩

#print axioms validPow_head
#print axioms validPow_grid
#print axioms traceLog_indices
#print axioms actual_stage_info
#print axioms actual_stage_schedule
end ATG.PaperIVSeries1084
