import PaperIHardStandardFailure

/-! Actual bounded metadata and canonical string transfer for the original
three-string-quantifier lower statement. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.CanonicalStrings ATG.PaperII ATG.PaperII.RawParser
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open PaperI.PrefixStandard PaperI.InvalidSearchTrace
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem metadataBound_std (d : Nat) (a : NTerm) (n : NEnv listModel) (s : SEnv listModel) :
    (show Nat from evalTerm listModel n s (metadataBound d a))=(show Nat from evalTerm listModel n s a)^d := by
  induction d with
  | zero=>rfl
  | succ d ih=>
    change (show Nat from evalTerm listModel n s a)*(show Nat from evalTerm listModel n s (metadataBound d a))=_
    rw [ih,pow_succ,Nat.mul_comm]

theorem lowerBoundValue_std (d : Nat) (E Z Y : stdCanonical.Str) :
    (show Nat from lowerBoundValue stdCanonical d E Z Y)=(Z.val.length+Y.val.length+E.val.length+2)^(d+2) := by
  unfold lowerBoundValue lowerMetadataBound
  rw [std_termI,metadataBound_std]
  rfl

theorem width_le_header (q : Nat) : width q≤q+2 := by
  unfold width
  have h:=Nat.log2_le_self (q+1)
  omega

theorem lower_metadata_bounded (d q l : Nat) (E Z f w : Bits)
    (hq:q≤E.length+1) (hl:l≤(f.length+2)^d) :
    let T:=(f.length+2)^d
    let B:=(Z.length+(pairEncode f w).length+E.length+2)^(d+2)
    w.length≤B ∧ l≤B ∧ T≤B ∧ f.length≤B ∧ width q≤B ∧ q≤B := by
  let A:=Z.length+(pairEncode f w).length+E.length+2
  let B:=A^(d+2)
  have hA : 0<A := by unfold A;omega
  have hY : (pairEncode f w).length=f.length+1+f.length+w.length+1 := by simp [pairEncode];omega
  have hn : f.length+2≤A := by unfold A;omega
  have hm : w.length≤A := by unfold A;omega
  have hq':q+2≤A := by unfold A;omega
  have hAb:A≤B := by
    calc
      A=A^1 := by simp
      _≤B:=Nat.pow_le_pow_right hA (by omega)
  have hT : (f.length+2)^d≤B := by
    exact (Nat.pow_le_pow_left hn d).trans (Nat.pow_le_pow_right hA (by omega))
  exact ⟨hm.trans hAb,hl.trans hT,hT,(by omega : f.length≤A).trans hAb,
    (width_le_header q).trans (hq'.trans hAb),(by omega : q≤A).trans hAb⟩

theorem pairEncode_canonical (f w : Bits) : Canon (pairEncode f w) := by
  exact std_mark_canon (List.replicate f.length true++[false]++f++w)

theorem standardPacked_canonical (C : Code) (F : Bits) (T : Nat) (cs : List Config) :
    Canon (standardPacked C F T cs) := by
  exact Or.inr (by simp [standardPacked,packTrace,mark])

theorem invalidNativeTrace_canonical (q n T : Nat) (E Z F : Bits)
    (ht:Eval listModel (dynamicEnv q (width q) n T) (traceStrings E Z F) invalidNativeTraceFormula) :
    Canon Z := by
  have h := (invalidBody_sem q n T E Z F).mp ht.2
  let m:=(q+2)*width q+(T+1)*(wireCodec .search q n T).size
  obtain ⟨he,_⟩:=marked_of_length_bit Z m h.2.2.1 h.2.2.2.1
  rw [he]
  exact std_mark_canon _

theorem lowerPhysical_std (E Z Y : stdCanonical.Str) :
    (fun i=>(lowerPhysical stdCanonical E Z Y i).val)=lowerPhysical listModel E.val Z.val Y.val := by
  funext i
  by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [lowerPhysical,h0,h1]

theorem lowerNums_std (q b n T l m : Nat) :
    lowerNums stdCanonical q b n T l m=lowerNums listModel q b n T l m := rfl

theorem standard_matrix_canonical (p : Formula) (q b n T l m : Nat) (E Z Y : stdCanonical.Str)
    (h:Eval listModel (lowerNums listModel q b n T l m) (lowerPhysical listModel E.val Z.val Y.val) p) :
    Eval stdCanonical (lowerNums stdCanonical q b n T l m) (lowerPhysical stdCanonical E Z Y) p := by
  rw [std_evalI,lowerPhysical_std,lowerNums_std]
  exact h

theorem standard_witness_bounds (d q l : Nat) (E Z : stdCanonical.Str) (f w : Bits)
    (hq:q≤E.val.length+1) (hl:l≤(f.length+2)^d) :
    let Y:stdCanonical.Str:=⟨pairEncode f w,pairEncode_canonical f w⟩
    let B:=lowerBoundValue stdCanonical d E Z Y
    stdCanonical.le w.length B ∧ stdCanonical.le l B ∧ stdCanonical.le ((f.length+2)^d) B ∧
      stdCanonical.le f.length B ∧ stdCanonical.le (width q) B ∧ stdCanonical.le q B := by
  dsimp only
  change w.length≤(show Nat from lowerBoundValue stdCanonical d E Z ⟨pairEncode f w,pairEncode_canonical f w⟩) ∧ _
  -- Rebase the same numeric expression once for each metadata component.
  have hB:=lowerBoundValue_std d E Z ⟨pairEncode f w,pairEncode_canonical f w⟩
  change w.length≤(show Nat from lowerBoundValue stdCanonical d E Z ⟨pairEncode f w,pairEncode_canonical f w⟩) ∧
    l≤(show Nat from lowerBoundValue stdCanonical d E Z ⟨pairEncode f w,pairEncode_canonical f w⟩) ∧
    (f.length+2)^d≤(show Nat from lowerBoundValue stdCanonical d E Z ⟨pairEncode f w,pairEncode_canonical f w⟩) ∧
    f.length≤(show Nat from lowerBoundValue stdCanonical d E Z ⟨pairEncode f w,pairEncode_canonical f w⟩) ∧
    width q≤(show Nat from lowerBoundValue stdCanonical d E Z ⟨pairEncode f w,pairEncode_canonical f w⟩) ∧
    q≤(show Nat from lowerBoundValue stdCanonical d E Z ⟨pairEncode f w,pairEncode_canonical f w⟩)
  rw [hB]
  exact lower_metadata_bounded d q l E.val Z.val f w hq hl

#print axioms metadataBound_std
#print axioms lowerBoundValue_std
#print axioms width_le_header
#print axioms lower_metadata_bounded
#print axioms pairEncode_canonical
#print axioms standardPacked_canonical
#print axioms invalidNativeTrace_canonical
#print axioms lowerPhysical_std
#print axioms lowerNums_std
#print axioms standard_matrix_canonical
#print axioms standard_witness_bounds
end
end PaperI.HardNative
