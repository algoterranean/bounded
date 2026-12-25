import PaperIVBalancedSparse1081

/-! The actual emitted normalized sparse-rank formula, including literal
incidence constraints, holds on the standard canonical coefficient word
of every compiled LOC instance. -/
namespace ATG.PaperIVBalanced1081
open PaperIVBalanced1079 PaperIVBalanced1080 PaperIVBalanced1078 PaperIVBalanced1077
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail
open ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings

theorem sparseInput_stdCanonical {n m : Nat} (R : System (Fin (n+1)) m)
    (W : stdCanonical.Str) (hw : ThreeWidth R) (hd : ThreeDegree R) :
    Eval stdCanonical (fun i=>if i=0 then n else m)
      (fun i=>if i=0 then canonWord (coefficientWord R) else W) sparseInput := by
  rw [std_absoluteness]
  have hn : stdInclusion.nImage (fun i=>if i=0 then n else m)=env n m:=rfl
  have hS : stdInclusion.sImage (fun i=>if i=0 then canonWord (coefficientWord R) else W)=
      strings (coefficientWord R) W.val := by
    funext i; by_cases h:i=0 <;>
      simp [stdInclusion,InitialEmbedding.sImage,strings,h,canonWord,
        trim_of_canon _ (coefficientWord_canon R)]
  rw [hn,hS]
  exact sparseInput_std R W.val hw hd

theorem sparseInput_positive {d m : Nat} (R : System (Fin d) m) (hd : 0<d)
    (W : stdCanonical.Str) (hw : ThreeWidth R) (he : ThreeDegree R) :
    Eval stdCanonical (fun i=>if i=0 then d-1 else m)
      (fun i=>if i=0 then canonWord (coefficientWord R) else W) sparseInput := by
  cases d with
  | zero=>omega
  | succ n=>exact sparseInput_stdCanonical R W hw he

theorem literal_sparse_of_rank {d m : Nat} (R : System (Fin d) m) (hd : 0<d)
    (hw : ThreeWidth R) (he : ThreeDegree R)
    (h : Holds stdCanonical (fun i=>if i=0 then d-1 else m)
      (fun _=>canonWord (coefficientWord R)) rankOnly) :
    Holds stdCanonical (fun i=>if i=0 then d-1 else m)
      (fun _=>canonWord (coefficientWord R)) sparseRankOnly := by
  let ne : NEnv stdCanonical:=fun i=>if i=0 then d-1 else m
  let se : SEnv stdCanonical:=fun _=>canonWord (coefficientWord R)
  obtain ⟨W,hW⟩:=h
  refine ⟨W,?_⟩
  change Eval stdCanonical ne (push W se) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) rankSpec) at hW
  change Eval stdCanonical ne (push W se) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseRankSpec)
  rw [eval_subBound] at hW ⊢
  have henv : subSEnv stdCanonical (push W se) (fun i=>if i=0 then 1 else 0)=
      fun i=>if i=0 then canonWord (coefficientWord R) else W := by
    funext i; by_cases h:i=0 <;> simp [subSEnv,push,se,h]
  rw [henv] at hW ⊢
  exact ⟨sparseInput_positive R hd W hw he,hW⟩

theorem loc_literal_sparse_totality {n k l w : Nat} (L : LOC n k l w) :
    Holds stdCanonical
      (fun i=>if i=0 then (coordinateList L.system).length-1
        else (PaperIVBalanced1078.canonicalRows L.system).length)
      (fun _=>canonWord (coefficientWord L.packed)) sparseRankOnly := by
  apply literal_sparse_of_rank L.packed (coordinateList_pos L.system (allocWire_pos n (k+l+l) w))
  · exact packed_width L.system (gate_support _)
  · exact packed_degree L.system (gate_support _)
  · exact loc_literal_totality L

end ATG.PaperIVBalanced1081
