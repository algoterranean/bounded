import PaperIVBalancedSparseLiteral1081

/-! Actual standard-model literal rank witness extraction, not just
existence. Decode the first row of the supplied marked matrix; the
C1079 bare-model extraction and packed row equivalences transport it
to the original finite LOC input, which is a local optimum. -/
namespace ATG.PaperIVBalanced1081
open PaperIVBalanced1079 PaperIVBalanced1080 PaperIVBalanced1078 PaperIVBalanced1077
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail
open ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings
open SparsePLSPoint

def readFirst {d : Nat} (W : stdCanonical.Str) : Fin d→Bool := fun i=>W.val.getD i.val false

theorem actual_vector_word {n : Nat} (Z : stdCanonical.Str) (hZ : VLayout stdCanonical n Z) :
    Z.val=vectorWord (readFirst (d:=n+1) Z) := by
  have hlen : Z.val.length=n+2 := by
    have hu : Z.val.length≤n+2:=hZ.1
    have hl : n+1<Z.val.length:=rawBit_lt hZ.2.1
    omega
  apply List.ext_getElem (by simp [vectorWord,hlen])
  intro i h1 h2
  have hget1 : Z.val.getD i false=Z.val[i] := by
    simp [List.getD,List.getElem?_eq_getElem h1]
  have hget2 : (vectorWord (readFirst (d:=n+1) Z)).getD i false=(vectorWord (readFirst (d:=n+1) Z))[i] := by
    simp [List.getD,List.getElem?_eq_getElem h2]
  rw [←hget1,←hget2]
  by_cases hi : i<n+1
  · exact (vectorWord_exact (readFirst Z) ⟨i,hi⟩).symm
  · have he : i=n+1:=by omega
    subst i
    rw [vectorWord_marker]
    exact hZ.2.1

theorem bool_of_true_iff (a b : Bool) (h : a=true ↔ b=true) : a=b := by cases a <;> cases b <;> simp_all

theorem literal_rank_decodes {n m : Nat} (R : System (Fin (n+1)) m)
    (W : stdCanonical.Str)
    (hW : Eval stdCanonical (fun i=>if i=0 then n else m)
      (fun i=>if i=0 then canonWord (coefficientWord R) else W) rankSpec) :
    SourcePoint R (readFirst W) := by
  let ne : NEnv stdCanonical:=fun i=>if i=0 then n else m
  let I:=canonWord (coefficientWord R)
  have hw : MLayout stdCanonical n W :=
    (matrixLayout_semantics _ _ _).mp hW.2.1
  obtain ⟨Z,hZ,hfirst⟩:=extractVector stdCanonical std_satisfies_V0 ne
    (fun i=>if i=0 then I else W) hw
  change VLayout stdCanonical n Z at hZ
  change FirstRow stdCanonical n Z W at hfirst
  have hrow := (rows_same stdCanonical ne I Z W hw hfirst).mpr hW.2.2
  have hword := actual_vector_word Z hZ
  rw [std_absoluteness] at hrow
  have hN : stdInclusion.nImage ne=env n m:=rfl
  have hS : stdInclusion.sImage (fun i=>if i=0 then I else Z)=
      strings (coefficientWord R) (vectorWord (readFirst (d:=n+1) Z)) := by
    funext i; by_cases h:i=0 <;> simp [stdInclusion,InitialEmbedding.sImage,I,strings,h,canonWord,
      trim_of_canon _ (coefficientWord_canon R),hword]
  rw [hN,hS] at hrow
  have hh := (checks_std R (readFirst Z)).mp hrow
  have hzw : readFirst (d:=n+1) Z=readFirst W := by
    funext i
    exact bool_of_true_iff _ _ (hfirst i.val (Nat.le_of_lt_succ i.isLt))
  refine ⟨?_,⟨0,?_⟩⟩
  · rw [←hzw]; exact hh
  · exact hw.2.2.1

theorem literal_rank_decodes_positive {d m : Nat} (R : System (Fin d) m) (hd : 0<d)
    (W : stdCanonical.Str)
    (hW : Eval stdCanonical (fun i=>if i=0 then d-1 else m)
      (fun i=>if i=0 then canonWord (coefficientWord R) else W) rankSpec) :
    SourcePoint R (readFirst W) := by
  cases d with
  | zero=>omega
  | succ n=>exact literal_rank_decodes R W hW

theorem packed_source_decodes {n m : Nat} (R : System (Fin n) m) (hs : ∀ r,(supportList R r).length≤3)
    (z : Fin (coordinateList R).length→Bool) (hz : SourcePoint (packedSystem R) z) :
    SourcePoint R (PaperIVBalanced1078.project (z∘coordinateIndex R)) := by
  let y:=z∘coordinateIndex R
  have he : y∘coordinateAt R=z := by
    funext i
    exact congrArg z (coordinateIndex_at R i)
  have hpoint : LiteralPoint (PaperIVBalanced1078.canonicalRows R) y := by
    apply (packed_literal_point R hs y).mpr
    rwa [he]
  exact project_literal R (List.finRange m) (rootList n) (copies R)
    List.mem_finRange (rootList_covers n) (copies_cover R) y hpoint

def LOC.decode {n k l w : Nat} (L : LOC n k l w)
    (z : Fin (coordinateList L.system).length→Bool) : Fin n→Bool :=
  fun i=>z (coordinateIndex L.system (.inl (wireIndex (.inl (input i)))))

theorem loc_packed_decodes {n k l w : Nat} (L : LOC n k l w)
    (z : Fin (coordinateList L.system).length→Bool) (hz : SourcePoint L.packed z) :
    L.optimal (LOC.decode L z) := by
  have hsupport:=gate_support (indexedRows L.program L.candidate L.candidateCost L.currentCost)
  have hh:=packed_source_decodes L.system hsupport z hz
  have h:=indexed_nonzero_optimum L.program L.candidate L.candidateCost L.currentCost _
    hh (loc_composition L)
  change unsignedValue (costWord L.program L.currentCost (LOC.decode L z))≤
    unsignedValue (costWord L.program L.currentCost (neighbour L.program L.candidate (LOC.decode L z))) at h
  rw [loc_current_exact,loc_current_exact,loc_candidate_exact] at h
  exact h

theorem loc_literal_sparse_decodes {n k l w : Nat} (L : LOC n k l w)
    (W : stdCanonical.Str)
    (hW : Eval stdCanonical
      (fun i=>if i=0 then (coordinateList L.system).length-1
        else (PaperIVBalanced1078.canonicalRows L.system).length)
      (fun i=>if i=0 then canonWord (coefficientWord L.packed) else W) sparseRankSpec) :
    L.optimal (LOC.decode L (readFirst W)) :=
  loc_packed_decodes L _ (literal_rank_decodes_positive L.packed
    (coordinateList_pos L.system (allocWire_pos n (k+l+l) w)) W hW.2)

end ATG.PaperIVBalanced1081
