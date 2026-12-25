import PaperIVBalancedTypedLOC1087

/-! Exact standard typed source serializer instantiates the very same
C1085 original-source model compiler. Its actual sparse target is
feasible exactly iff a genuine ordinary LOC optimum exists; this
ordinary typed family is always feasible by the finite minimum
argument. No assumed cost evaluation or source identification remains. -/
namespace ATG.PaperIVBalanced1087
open ATG.TwoSorted FullFormula ATG.StandardV0 ATGPaperIIIV0Arith
open PaperIVBalanced1079 PaperIVBalanced1080 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084 PaperIVBalanced1085

theorem source_descriptor_operand_size {n k:Nat} (G:Program n k) (j:Nat) (hj:j<3) :
    (sourceDescriptor G j).val.length≤sourceM n k*(sourceR n k+1) := by
  unfold sourceDescriptor descriptor
  rw [if_pos hj]
  rw [←source_binary_length G]
  exact table_word_length _ _ _

theorem source_descriptor_tag_size {n k:Nat} (G:Program n k) :
    (sourceDescriptor G 3).val.length≤sourceM n k := by
  unfold sourceDescriptor descriptor
  rw [if_neg (by decide : ¬(3:Nat)<3)]
  rw [←source_binary_length G]
  exact tag_word_length _ _

theorem next_selector_size {n k l w:Nat} (L:LOC n k l w) :
    (nextSelector L).val.length≤(n+1)*(sourceR n k+1) :=
  table_word_length _ _ _
theorem cost_selector_size {n k l w:Nat} (L:LOC n k l w) :
    (costSelector L).val.length≤w*(sourceR n l+1) :=
  table_word_length _ _ _

def typedR (n k l:Nat) := sourceR n k+sourceR n l+1
def typedL (n k l:Nat) := sourceM n k+sourceM n l
def typedRows (n k l w rp:Nat) := outRowsM stdCanonical (cmpMaxM stdCanonical rp w)
  (pinRows stdCanonical (cmpCountM stdCanonical (glueCountM stdCanonical (blockCountM stdCanonical (typedL n k l)) n) w))
def typedDim (n k l w rp:Nat) := rectAreaM stdCanonical (cmpMaxM stdCanonical rp w)
  (pinRows stdCanonical (cmpCountM stdCanonical (glueCountM stdCanonical (blockCountM stdCanonical (typedL n k l)) n) w))

theorem typed_sparse_target {n k l w:Nat} (L:LOC n k l w) :
    ∃ rp D:Nat,∃ O:stdCanonical.Str,
      rp+1=blockAreaM stdCanonical (typedR n k l) ∧
      D+1=typedDim n k l w rp ∧
      Eval stdCanonical (numEnv D (typedRows n k l w rp)) (strEnv O O) sparseInput ∧
      (Holds stdCanonical (numEnv D (typedRows n k l w rp)) (fun _=>O) sparseRankOnly ↔
        ∃ x,L.optimal x) ∧
      Holds stdCanonical (numEnv D (typedRows n k l w rp)) (fun _=>O) sparseRankOnly := by
  have heN:n≤sourceR n k:=by unfold sourceR;omega
  have heC:n≤sourceR n l:=by unfold sourceR;omega
  obtain ⟨rp,D,O,hD,hR,hS,hE⟩:=internal_original_loc_sparse stdCanonical std_satisfies_V0
    (sourceDescriptor L.N) (sourceDescriptor L.C) (sourceR n k) (sourceR n l)
    (sourceM n k) (sourceM n l) n w (nextSelector L) (costSelector L) heN heC
    (source_descriptor_WF L.N) (source_descriptor_WF L.C) (next_selector_WF L) (cost_selector_WF L) (next_chart L)
  exact ⟨rp,D,O,hD,hR,hS,hE.trans (original_typed_totality_iff L),hE.mpr (typed_original_totality L)⟩

theorem typed_dimensions_exact (n k l w rp:Nat)
    (h:rp+1=blockAreaM stdCanonical (typedR n k l)) :
    let d:=3*(typedR n k l+1)+4*w+1
    let q:=3*typedL n k l+2*(n+1)+4*w+4
    typedDim n k l w rp=(q+1)*d ∧ typedRows n k l w rp=q*(1+d) := by
  let d:=3*(typedR n k l+1)+4*w+1
  let q:=3*typedL n k l+2*(n+1)+4*w+4
  change typedDim n k l w rp=(q+1)*d ∧ typedRows n k l w rp=q*(1+d)
  change rp+1=3*(typedR n k l+1) at h
  have hq:pinRows stdCanonical (cmpCountM stdCanonical (glueCountM stdCanonical (blockCountM stdCanonical (typedL n k l)) n) w)=q := by
    change (((3*typedL n k l+2*(n+1)+1)+w*4)+1)+1+1=q
    dsimp [q];omega
  have hd:suc stdCanonical (cmpMaxM stdCanonical rp w)=d := by
    change (rp+1+(w*4+0))+1=d
    dsimp [d];omega
  unfold typedDim typedRows rectAreaM outRowsM
  rw [hq,hd]
  change (q+1)*d=(q+1)*d ∧ q+q*d=q*(1+d)
  exact ⟨rfl,((Nat.mul_add q 1 d).trans (congrArg (fun t=>t+q*d) (Nat.mul_one q))).symm⟩

end ATG.PaperIVBalanced1087
