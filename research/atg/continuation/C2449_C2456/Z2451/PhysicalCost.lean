import PhysicalLoop
namespace ATG.PaperII.BatchPhysical2451
open BatchRuntime2443 (stageTicks prefixTicks prefixTicks_poly)
open BatchModel (Raw Row)
open PCMEnum (Routine)
open ATG.AdviceNative2431 (PolyMag Seq)
open ATG.PaperII.BatchPrefixRuntime (full full_length K)
open PNP.TM
noncomputable section
set_option maxHeartbeats 800000

/-- The remaining stage compiler must have an actual polynomial overhead
in its paid source-machine clocks, external seed and query lengths.
This is a local physical budget; it does not assert the final run. -/
def stageBudget (r:Routine)(C e:Nat)(m:Nat)(F:Raw)(ij:Pair):Nat:=
  C*(m+F.length+stageTicks r ij m+2)^e+C

def totalStageBudget (r:Routine)(C e:Nat)(m:Nat)(F:Raw)(ps:List Pair):Nat:=
  (ps.map (stageBudget r C e m F)).sum

theorem runBudget_le_total (r:Routine)(C e m:Nat)(F:Raw)(ps:List Pair):
    runBudget r (stageBudget r C e) m F ps≤totalStageBudget r C e m F ps:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    rw [runBudget]
    change _≤stageBudget r C e m F p+totalStageBudget r C e m F ps
    split <;> omega

theorem prefixTick_member (r:Routine)(m:Nat)(ps:List Pair)(p:Pair)(hp:p∈ps):
    stageTicks r p m≤prefixTicks r ps m:=by
  induction ps with
  | nil=>simp at hp
  | cons a ps ih=>
    change _≤stageTicks r a m+prefixTicks r ps m
    rcases List.mem_cons.mp hp with he|he
    · rw [he];omega
    · have h:=ih he
      omega

theorem totalStageBudget_bound (r:Routine)(C e m:Nat)(F:Raw)(ps:List Pair):
    totalStageBudget r C e m F ps≤
      ps.length*(C*(m+F.length+prefixTicks r ps m+2)^e+C):=by
  let B:=C*(m+F.length+prefixTicks r ps m+2)^e+C
  have h:∀ p∈ps,stageBudget r C e m F p≤B:=by
    intro p hp
    unfold stageBudget B
    have hh:=prefixTick_member r m ps p hp
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _
  unfold totalStageBudget
  have hs:∀ ls:List Pair,(∀ p∈ls,stageBudget r C e m F p≤B)→
      (ls.map (stageBudget r C e m F)).sum≤ls.length*B:=by
    intro ls
    induction ls with
    | nil=>simp
    | cons p ps ih=>
      intro hh
      have ha:=hh p (by simp)
      have ht:=ih (fun p hp=>hh p (List.mem_cons_of_mem _ hp))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact hs ps h

/-- For a fixed covered prefix, the aggregate physical stage overhead
is bounded by one exterior polynomial in the entire virtual input
length, irrespective of query contents. -/
theorem totalStageBudget_poly (r:Routine)(C e:Nat)(ps:List Pair):
    ∃ d,∀ m F,totalStageBudget r C e m F ps+1≤
      ((full (List.replicate m true) F).length+2)^d:=by
  obtain ⟨D,hD⟩:=prefixTicks_poly r ps
  have hn:PolyMag (fun n:Nat=>n+2):=⟨1,fun n=>by simp⟩
  have hB:PolyMag (fun n:Nat=>(n+2)^D):=⟨D,fun _=>Nat.le_refl _⟩
  have hp:=((PolyMag.constant ps.length).mul
    (((PolyMag.constant C).mul (BatchRuntime2443.poly_pow (hn.add hB) e)).add
      (PolyMag.constant C))).add (PolyMag.constant 1)
  obtain ⟨d,hd⟩:=hp
  refine ⟨d,fun m F=>?_⟩
  let n:Nat:=(full (List.replicate m true) F).length
  have hlen:n=m+F.length+1:=by unfold n;rw [full_length];simp [K];omega
  have hbase:m+F.length+prefixTicks r ps m+2≤n+2+(n+2)^D:=by
    have h:=hD m
    have hm:(m+2)^D≤(n+2)^D:=Nat.pow_le_pow_left (by omega) _
    omega
  have hmajor : totalStageBudget r C e m F ps+1≤
      ps.length*(C*(n+2+(n+2)^D)^e+C)+1:=by
    refine (Nat.add_le_add_right (totalStageBudget_bound _ _ _ _ _ _) 1).trans ?_
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)) _)) _
  exact hmajor.trans (hd n)

/-- Actual successful BRCP guard stage, appearing in a fixed prefix,
forces the linked machine to stop with the first checked matched row
within one fixed exterior degree. -/
theorem fixed_covered_run {s:Nat}(body:TM s)(r:Routine)(C e:Nat)
    (hb:BodyContract body r (stageBudget r C e))(i j:Nat):
    ∃ d,∀ m F row,m>i→m>j→(RawParser.parse (PaperI.Native.mark F)).isSome=true→guardStage r m F (i,j)=some row →
      ∃ v t,guardedRuntime r m F (schedule m)=some v ∧
        t≤((full (List.replicate m true) F).length+2)^d ∧
        (steps (linked body) (initConfig (linked body) (full (List.replicate m true) F)) t).state=
          .halted (verdict v.2.bit) := by
  let ps:=FiniteFairIndices.squarePrefix (max i j+1)
  obtain ⟨d,hd⟩:=totalStageBudget_poly r C e ps
  refine ⟨d,?_⟩
  intro m F row hi hj hf hs
  have hmem:(i,j)∈ps:=(FiniteFairIndices.square_mem _ _ _).mpr ⟨by omega,by omega⟩
  obtain ⟨v,hv⟩:=guarded_success r m F ps (i,j) row hmem hs
  obtain ⟨tail,ht⟩:=FiniteFairIndices.nested_prefix (max i j+1) m (by omega)
  have he: schedule m=ps++tail:=ht
  have hfull:guardedRuntime r m F (schedule m)=some v:=by
    rw [he];exact guarded_prefix_stable _ _ _ _ _ _ hv
  obtain ⟨t,htime,hr⟩:=linked_run body r _ hb m F v hf hfull
  rw [he,runBudget_prefix_stable _ _ _ _ _ _ _ hv] at htime
  exact ⟨v,t,hfull,htime.trans ((Nat.add_le_add_right (runBudget_le_total _ _ _ _ _ _) 1).trans (hd m F)),hr⟩

#print axioms prefixTick_member
#print axioms totalStageBudget_bound
#print axioms totalStageBudget_poly
#print axioms fixed_covered_run
end
end ATG.PaperII.BatchPhysical2451
