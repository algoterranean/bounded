import PhysicalLinkedRepair
import GuardedLinked2463
import PhysicalCost
namespace ATG.PaperII.BatchPhysical2459
open ATG.PaperII.BatchPhysical2451 PNP.TM
open ATG.PaperII.BatchRuntime2443
open ATG.PaperII.BatchModel (Raw Row)
open ATG.PaperII.PCMEnum (Routine)
open ATG.AdviceNative2431 (PolyMag)
open ATG.PaperII.BatchPrefixRuntime (full full_length K)
noncomputable section
set_option maxHeartbeats 1000000

theorem local_exec_equiv {s:Nat}(body:TM s)(r:Routine)(C e:Nat)
    (hb:BodyEquiv body r (stageBudget r C e)):LocalExec body r:=by
  intro i j
  let ps:=FiniteFairIndices.squarePrefix (max i j+1)
  obtain ⟨d,hd⟩:=totalStageBudget_poly r C e ps
  refine ⟨d,max i j+1,?_⟩
  intro m F row hm hf hs
  have hmem:(i,j)∈ps:=(FiniteFairIndices.square_mem _ _ _).mpr ⟨by omega,by omega⟩
  obtain ⟨v,hv⟩:=guarded_success r m F ps (i,j) row hmem hs
  obtain ⟨tail,ht⟩:=FiniteFairIndices.nested_prefix (max i j+1) m hm
  have he:schedule m=ps++tail:=ht
  have hfull:guardedRuntime r m F (schedule m)=some v:=by
    rw [he];exact guarded_prefix_stable _ _ _ _ _ _ hv
  obtain ⟨t,htime,hr⟩:=linked_equiv body r _ hb m F v hf hfull
  rw [he,runBudget_prefix_stable _ _ _ _ _ _ _ hv] at htime
  exact ⟨v,t,hfull,htime.trans ((Nat.add_le_add_right (runBudget_le_total _ _ _ _ _ _) 1).trans (hd m F)),hr⟩

theorem bad_exec_equiv {s:Nat}(body:TM s)(C e:Nat)
    (hb:MalformedEquiv body C e):BadExec body:=by
  have hp:PolyMag (fun n=>C*(n+2)^e+C+1):=
    (((PolyMag.constant C).mul ⟨e,fun _=>Nat.le_refl _⟩).add (PolyMag.constant C)).add (PolyMag.constant 1)
  obtain ⟨d,hd⟩:=hp
  refine ⟨d,0,?_⟩
  intro m F hm hf
  obtain ⟨t,ht,hstate⟩:=linked_equiv_malformed body C e hb m F hf
  let n := (full (List.replicate m true) F).length
  have hn:n=m+F.length+1:=by unfold n; rw [full_length]; simp [K]; omega
  have hc:C*(m+F.length+2)^e+C+1≤C*(n+2)^e+C+1:=
    Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _) _
  exact ⟨t,ht.trans (hc.trans (hd n)),hstate⟩

#print axioms local_exec_equiv
#print axioms bad_exec_equiv
end
end ATG.PaperII.BatchPhysical2459
