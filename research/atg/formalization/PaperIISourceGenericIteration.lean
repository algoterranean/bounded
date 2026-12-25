import PaperIISourceRecursionComplete
set_option maxHeartbeats 400000
namespace ATG.PaperII.SourceGenericIteration
open PaperI.Native PCMKernelClosure PCMSearchTwin PCMClocked
open PCMSearchBuffer (srun)
open SourceRecursionClockPlan SourceRecursionComplete
noncomputable section

def sequence (init body:Word→Word)(n:Nat)(params:Word):Nat→Word
  | 0=>init (pairRaw (List.replicate n true) params)
  | i+1=>body (sequence init body n params i)

theorem generic_iteration (init body:Word→Word)(hi:WRep init)(hb:WRep body)
    (e:Nat)(hsize:∀ n params i,i≤n→
      (sequence init body n params i).length+2≤((pairRaw (List.replicate n true) params).length+2)^e):
    ∃ r:PCMEnum.Routine,∀ n params,
      searchValue r (mark (pairRaw (List.replicate n true) params))=mark (sequence init body n params n):=by
  obtain ⟨P,a,ha,hP⟩:=PCMPairTransforms.field_total init hi
  obtain ⟨Q,c,hc,hQ⟩:=PCMPairTransforms.field_total body hb
  let d:=2*(max (max a e) (e*c))+1
  refine ⟨routine (compiled P Q d) (2*d+17),fun n params=>?_⟩
  let X:=pairRaw (List.replicate n true) params
  let b:=X.length+2
  let L:=b^d
  have hd:0<d:=by dsimp [d];omega
  have hs:PCMTwoClockWrapper.swap d=false:=by simp [PCMTwoClockWrapper.swap,d]
  have hb':1<b:=by dsimp [b];omega
  have hda:a<d:=by dsimp [d];omega
  have hde:e<d:=by dsimp [d];omega
  have hdc:e*c<d:=by dsimp [d];omega
  have hPA:b^a<L:=Nat.pow_lt_pow_right hb' hda
  obtain ⟨u,hu,hstate,hout⟩:=hP X L (Nat.le_of_lt hPA)
  rw [base_eq_srun] at hstate hout
  have hu':u≤L-1:=by change u≤b^a at hu;omega
  have he:srun P X L (L-1)=srun P X L u:=by
    rw [show L-1=u+((L-1)-u) by omega,srun_frozen _ _ _ _ _ (by rw [hstate])]
  apply compiled_run P Q d n params (sequence init body n params) hd hs
  · exact he ▸ hstate
  · exact he ▸ hout
  · intro i hx
    have hl:=hsize n params i hx
    change (sequence init body n params i).length+2≤b^e at hl
    have hp:b^e<L:=Nat.pow_lt_pow_right hb' hde
    change (sequence init body n params i).length+1≤L
    omega
  · intro i hx
    have hl:=hsize n params i (by omega)
    change (sequence init body n params i).length+2≤b^e at hl
    have hp:((sequence init body n params i).length+2)^c<L:=by
      apply lt_of_le_of_lt (Nat.pow_le_pow_left hl c)
      rw [←Nat.pow_mul]
      exact Nat.pow_lt_pow_right hb' hdc
    obtain ⟨w,hw,hs',ho'⟩:=hQ (sequence init body n params i) L (Nat.le_of_lt hp)
    rw [base_eq_srun] at hs' ho'
    exact ⟨w,hw.trans_lt hp,hs',ho'⟩

/-- Same iteration as a genuine WRep on arbitrary raw inputs, exact
on well-formed supplied unary-counter pairs. -/
theorem generic_iteration_wrep (init body:Word→Word)(hi:WRep init)(hb:WRep body)
    (e:Nat)(hsize:∀ n params i,i≤n→
      (sequence init body n params i).length+2≤((pairRaw (List.replicate n true) params).length+2)^e):
    ∃ f:Word→Word,WRep f ∧ ∀ n params,
      f (pairRaw (List.replicate n true) params)=sequence init body n params n:=by
  obtain ⟨r,hr⟩:=generic_iteration init body hi hb e hsize
  refine ⟨fun w=>strip (searchRaw r w),PCMWordCompFull.wordComp strip _ PCMStrip.strip_rep
    (PCMRunSearchFull.runSearch r),fun n params=>?_⟩
  unfold searchRaw
  change strip (searchValue r (mark (pairRaw (List.replicate n true) params)))=_
  rw [hr]
  simp [strip,unmark_mark]
#print axioms generic_iteration
#print axioms generic_iteration_wrep
end
end ATG.PaperII.SourceGenericIteration
