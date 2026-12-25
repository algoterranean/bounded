import PaperIVSeries1082BinarySentence
import PaperIVSeries1082Word

namespace ATG.PaperIVSeries1082
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut
open ATG.CanonicalStrings
noncomputable section
set_option maxHeartbeats 3000000

def refWidth (l : Nat) := 3*l+12
def microCount (l : Nat) := 3*l+10
def zeroPowRow : PowRow := ⟨0,0,0,0⟩
def powerFields (r : PowRow) := [r.exponent,r.child,r.square,r.value]
def paddedPowerFields (l : Nat) (rows : List PowRow) :=
  (List.range (microCount l)).flatMap fun i=>powerFields (rows.getD i zeroPowRow)
def stageFields (l : Nat) (w : StageWitness) :=
  [w.row.p,w.row.q,w.row.inner,w.row.outer,w.innerTrace.length,w.outerTrace.length] ++
  paddedPowerFields l w.innerTrace ++ paddedPowerFields l w.outerTrace

def refFields (l n : Nat) := (checkerWitness n).flatMap (stageFields l)
def packedReferenceFields (l n : Nat) := packing (refWidth l) (refFields l n)

theorem paddedPower_length (l : Nat) (rows : List PowRow) :
    (paddedPowerFields l rows).length=microCount l*4 := by
  simp [paddedPowerFields,powerFields,List.length_flatMap,List.map_const,List.sum_replicate]

theorem stageFields_length (l : Nat) (w : StageWitness) :
    (stageFields l w).length=6+8*microCount l := by
  simp [stageFields,paddedPower_length]
  omega

theorem refFields_length (l n : Nat) :
    (refFields l n).length=(checkerWitness n).length*(6+8*microCount l) := by
  simp [refFields,List.length_flatMap,stageFields_length,List.map_const,List.sum_replicate]

theorem checker_size_le (n l : Nat) (hn:n<2^l) : Nat.size (n+1)≤l+1 := by
  exact (size_succ_le_succ_size n).trans (Nat.add_le_add_right (Nat.size_le.mpr hn) 1)

theorem stage_power_lengths (l n : Nat) (hn:n<2^l)
    (w : StageWitness) (hw:w∈checkerWitness n) :
    w.innerTrace.length≤microCount l ∧ w.outerTrace.length≤microCount l := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
  obtain ⟨hp,hq,hi,ho⟩ := checker_rows_bounded n r hr
  have h1 := (Nat.size_le_size hq).trans (pairBound_bits n)
  have h2 := (Nat.size_le_size hi).trans (capBound_bits n)
  have h3 := powRecord_length (cap n r.q) 10 r.q
  have h4 := powRecord_length (cap n r.q) 10 r.inner
  have hs := checker_size_le n l hn
  change (powRecord (cap n r.q) 10 r.q).rows.length≤microCount l ∧
    (powRecord (cap n r.q) 10 r.inner).rows.length≤microCount l
  unfold microCount
  constructor <;> omega

theorem powerFields_bounded (l n : Nat) (hn:n<2^l) (w : StageWitness) (hw:w∈checkerWitness n)
     (rows : List PowRow) (hr:rows=w.innerTrace∨rows=w.outerTrace) :
     ∀ x∈paddedPowerFields l rows,x<2^refWidth l := by
  intro x hx
  obtain ⟨i,hi,hxi⟩:=List.mem_flatMap.mp hx
  have hs:=checker_size_le n l hn
  by_cases hj:i<rows.length
  · have hmem : rows.getD i zeroPowRow∈rows := by
      simpa [List.getD,List.getElem?_eq_getElem,hj] using List.getElem_mem hj
    have hrow := checker_power_row_binary_fields n w hw (rows.getD i zeroPowRow)
      (by rcases hr with rfl|rfl <;> tauto)
    simp only [powerFields,List.mem_cons,List.not_mem_nil,or_false] at hxi
    rcases hxi with h|h|h|h <;> subst x <;>
      apply Nat.size_le.mp <;> unfold refWidth <;> omega
  · have hget:rows.getD i zeroPowRow=zeroPowRow:=by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hj)];rfl
    rw [hget] at hxi
    simp [powerFields,zeroPowRow] at hxi
    subst x
    positivity

theorem stageFields_bounded (l n : Nat) (hn:n<2^l) (w : StageWitness) (hw:w∈checkerWitness n) :
    ∀ x∈stageFields l w,x<2^refWidth l := by
  intro x hx
  have hs:=checker_size_le n l hn
  have hlen:=stage_power_lengths l n hn w hw
  have hrow : w.row∈(checkerResult n).rows := by
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
    exact hr
  have hvals:=(checker_log_binary_resources n).2 w.row hrow
  simp only [stageFields,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with ((h|h|h|h|h|h)|hi)|ho
  · subst x;apply Nat.size_le.mp;unfold refWidth;omega
  · subst x;apply Nat.size_le.mp;unfold refWidth;omega
  · subst x;apply Nat.size_le.mp;unfold refWidth;omega
  · subst x;apply Nat.size_le.mp;unfold refWidth;omega
  · subst x
    have h : w.innerTrace.length≤refWidth l:=by unfold microCount at hlen;unfold refWidth;omega
    exact h.trans_lt (Nat.lt_pow_self (by decide : 1<2))
  · subst x
    have h : w.outerTrace.length≤refWidth l:=by unfold microCount at hlen;unfold refWidth;omega
    exact h.trans_lt (Nat.lt_pow_self (by decide : 1<2))
  · exact powerFields_bounded l n hn w hw _ (Or.inl rfl) _ hi
  · exact powerFields_bounded l n hn w hw _ (Or.inr rfl) _ ho

theorem refFields_bounded (l n : Nat) (hn:n<2^l) :
    ∀ x∈refFields l n,x<2^refWidth l := by
  intro x hx
  obtain ⟨w,hw,hx⟩:=List.mem_flatMap.mp hx
  exact stageFields_bounded l n hn w hw x hx

theorem packedReference_length (l n : Nat) (hn:n<2^l) :
    (packedReferenceFields l n).length≤(l+3)*(6+8*microCount l)*refWidth l+1 := by
  rw [packedReferenceFields,packing_length,refFields_length]
  have hs:=checker_size_le n l hn
  have hc:=checker_log_length n
  have hrows : (checkerWitness n).length≤l+3:=by unfold checkerWitness;rw [List.length_map];omega
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrows)

theorem packedReference_exact_field (l n j : Nat) (hn:n<2^l) (hj:j<(refFields l n).length) :
    decodeBits (slice (refWidth l) j (packedReferenceFields l n))=(refFields l n).getD j 0 :=
  decode_packing _ _ _ hj (refFields_bounded l n hn)

theorem packedReference_canon (l n : Nat) : Canon (packedReferenceFields l n) :=
  packing_canon _ _

open ATG.NonstandardArithmetic ATG.PaperIHorizonCut1072 Filter

theorem referenceFields_retained (X : Nat→List Bool) (l : Nat→Nat) (hl:RN ultraBase l) :
    RN ultraBase (fun i=>(packedReferenceFields (l i) (binPrefix (X i) (l i))).length) := by
  have h3:=rn_const ultraBase 3
  have hM:=rn_add (rn_mul h3 hl) (rn_const ultraBase 10)
  have hK:=rn_add (rn_mul h3 hl) (rn_const ultraBase 12)
  have hL:=rn_add (rn_mul (rn_mul (rn_add hl h3)
    (rn_add (rn_const ultraBase 6) (rn_mul (rn_const ultraBase 8) hM))) hK) (rn_const ultraBase 1)
  exact rn_mono hL (Filter.Eventually.of_forall fun i=>packedReference_length (l i)
    (binPrefix (X i) (l i)) (binPrefix_bound (X i) (l i)))

theorem referenceStageCount_retained (X : Nat→List Bool) (l : Nat→Nat) (hl:RN ultraBase l) :
    RN ultraBase (fun i=>(checkerWitness (binPrefix (X i) (l i))).length) := by
  exact rn_mono (rn_add hl (rn_const ultraBase 3)) (Filter.Eventually.of_forall fun i=>by
    have hs:=checker_size_le (binPrefix (X i) (l i)) (l i) (binPrefix_bound (X i) (l i))
    have hc:=checker_log_length (binPrefix (X i) (l i))
    unfold checkerWitness
    rw [List.length_map]
    omega)

/-- Exact rectangular flattened-field retrieval, useful for constructing
the literal bounded verifier addresses in the following cycle. -/
theorem flatMap_getD_rect {α : Type} (xs : List α) (f : α→List Nat)
    (w : Nat) (h : ∀ a∈xs,(f a).length=w) (i j : Nat) (hi:i<xs.length) (hj:j<w)
    (d : α) :
    (xs.flatMap f).getD (i*w+j) 0=(f (xs.getD i d)).getD j 0 := by
  induction xs generalizing i with
  | nil=>simp at hi
  | cons a xs ih=>
    have ha:=h a (List.mem_cons_self ..)
    have htail : ∀ x∈xs,(f x).length=w:=fun x hx=>h x (List.mem_cons_of_mem _ hx)
    cases i with
    | zero=>
      simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by rw [ha];exact hj)]
    | succ i=>
      simp only [List.flatMap_cons,List.getD_cons_succ]
      rw [Nat.succ_mul,show i*w+w+j=w+(i*w+j) by omega,
        List.getD_append_right _ _ _ _ (by rw [ha];omega),ha,Nat.add_sub_cancel_left]
      exact ih htail i (by simpa using hi)

theorem paddedPower_field (l : Nat) (rows : List PowRow) (i j : Nat)
    (hi:i<microCount l) (hj:j<4) :
    (paddedPowerFields l rows).getD (i*4+j) 0=(powerFields (rows.getD i zeroPowRow)).getD j 0 := by
  unfold paddedPowerFields
  rw [flatMap_getD_rect _ _ 4 (by intro a ha;simp [powerFields]) _ _ (by simpa using hi) hj 0]
  have he : (List.range (microCount l)).getD i 0=i:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_range hi,Option.getD_some]
  rw [he]

def defaultStage : StageWitness := ⟨⟨0,0,0,0⟩,[],[]⟩

theorem reference_stage_exact (l n i j : Nat)
    (hi:i<(checkerWitness n).length) (hj:j<6+8*microCount l) :
    (refFields l n).getD (i*(6+8*microCount l)+j) 0=
      (stageFields l ((checkerWitness n).getD i defaultStage)).getD j 0 :=
  flatMap_getD_rect _ _ _ (fun a _=>stageFields_length l a) _ _ hi hj defaultStage

theorem packed_reference_stage_exact (l n i j : Nat) (hn:n<2^l)
    (hi:i<(checkerWitness n).length) (hj:j<6+8*microCount l) :
    decodeBits (slice (refWidth l) (i*(6+8*microCount l)+j) (packedReferenceFields l n))=
      (stageFields l ((checkerWitness n).getD i defaultStage)).getD j 0 := by
  rw [packedReference_exact_field _ _ _ hn,reference_stage_exact _ _ _ _ hi hj]
  rw [refFields_length]
  have h:=Nat.mul_le_mul_right (6+8*microCount l) (by omega : i+1≤(checkerWitness n).length)
  rw [Nat.add_mul,one_mul] at h
  omega

end
end ATG.PaperIVSeries1082
