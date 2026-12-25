import PaperIIControllerFoldNative
set_option maxHeartbeats 500000
namespace ATG.PaperII.ControllerFoldNative
open PaperI.Native PCMKernelClosure ConePack Loader DynamicStages
open CanonicalClockNative (U)
noncomputable section

theorem stateBudget_drop (ss:List Stage) (i:Nat):stateBudget (ss.drop i)≤stateBudget ss:=by
  induction ss generalizing i with
  | nil=>simp [stateBudget]
  | cons s ss ih=>
    cases i with
    | zero=>rfl
    | succ i=>simp only [List.drop_succ_cons,stateBudget];have h:=ih i;omega

theorem stageWeight (s:Stage) (hs:legalStage s):
    s.generator.q+s.positive.q+s.negative.q+25≤26*(stageWord s).length:=by
  have hG:=serialize_length _ _ hs.1
  have hP:=serialize_length _ _ hs.2.1
  have hR:=serialize_length _ _ hs.2.2
  rw [stageWord,encode_exact]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  omega

theorem budget_words (ss:List Stage) (hl:∀ s∈ss,legalStage s):
    stateBudget ss≤26*(stagesWord ss).length:=by
  induction ss with
  | nil=>simp [stateBudget,stagesWord,encode]
  | cons s ss ih=>
    have hs:=stageWeight s (hl s (by simp))
    have ht:=ih (fun e he=>hl e (by simp [he]))
    change s.generator.q+s.positive.q+s.negative.q+25+stateBudget ss≤
      26*(encode (stageWord s::ss.map stageWord)).length
    rw [encode_cons_length]
    change _≤26*(2*(stageWord s).length+(stagesWord ss).length+2)
    omega

theorem marked_bound (C:Code) (hc:Legal .decision C):
    (markedCode .decision C).length≤C.q+2+972*C.q*(C.q+24):=by
  rw [serialize_length _ _ hc,decision_scans,rowWidth]
  have hw:width C.q≤C.q+2:=by unfold width;have:=Nat.log2_le_self (C.q+1);omega
  rw [Nat.mul_comm C.q 972]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by simpa [fields,tapes] using (show width C.q+22≤C.q+24 by omega))) _

theorem suffix_state_cap (b:Bool) (ss:List Stage) (i:Nat) (hi:i≤ss.length)
    (hl:∀ s∈ss,legalStage s):
    (state b ss i).length≤((params ss).length+2)^26 :=by
  let m:=(params ss).length+2
  let C:=compiled b (ss.drop i)
  have hm:2≤m:=by dsimp [m];omega
  have hp:(params ss).length=2*((stagesWord ss).length+ss.length)+5:=by
    rw [params,encode_exact];simp [U] <;> omega
  have hW:(stagesWord ss).length≤m:=by dsimp [m];omega
  have hi':i≤m:=by dsimp [m];omega
  have hq:C.q≤26*m:=by
    dsimp [C]
    rw [states_exact]
    exact (stateBudget_drop ss i).trans ((budget_words ss hl).trans (Nat.mul_le_mul_left _ hW))
  have hc:Legal .decision C:=compiled_legal_simple b _ (fun e he=>hl e (List.mem_of_mem_drop he))
  have hq2:C.q+24≤50*m:=by omega
  have hb:=marked_bound C hc
  have hM:972*C.q*(C.q+24)≤972*(26*m)*(50*m):=Nat.mul_le_mul (Nat.mul_le_mul_left _ hq) hq2
  have hM':972*(26*m)*(50*m)=1263600*(m*m):=by ring
  rw [hM'] at hM
  have hm1:m≤m*m:=Nat.le_mul_of_pos_right _ (by omega)
  have hm2:1≤m*m:=by omega
  have hCode:(markedCode .decision C).length≤1300000*(m*m):=by omega
  have hState:(state b ss i).length=2*((stagesWord ss).length+i+(markedCode .decision C).length)+7:=by
    rw [state,encode_exact]
    simp [U,C] <;> omega
  have hBound:(state b ss i).length≤3000000*(m*m):=by omega
  have hConst:3000000≤m^24:=(show 3000000≤2^24 by decide).trans (Nat.pow_le_pow_left hm 24)
  calc
    _ ≤ 3000000*(m*m):=hBound
    _ ≤ m^24*(m*m):=Nat.mul_le_mul_right _ hConst
    _ = m^26:=by ring

theorem full_fold_rep (b:Bool):
    ∃ f:Word→Word,WRep f ∧ ∀ ss:List Stage,(∀ s∈ss,legalStage s)→
      f (pairRaw (U ss.length) (params ss))=markedCode .decision (compiled b ss):=by
  obtain ⟨f,hf,ef⟩:=fold_rep b 26
  exact ⟨f,hf,fun ss hl=>ef ss hl (fun i hi=>suffix_state_cap b ss i hi hl)⟩

#print axioms stateBudget_drop
#print axioms stageWeight
#print axioms budget_words
#print axioms marked_bound
#print axioms suffix_state_cap
#print axioms full_fold_rep
end
end ATG.PaperII.ControllerFoldNative
