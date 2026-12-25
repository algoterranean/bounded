import PaperIVBalancedTotality1082
import PaperIVBalancedDecode1081
import PaperIVBalancedUnique1080

/-! Exact finite ordinary solver/witness contract and explicit polynomial
output sizes for the fully compiled two-circuit LOC family. The
hypothetical solver is assumed correct on the actual target problem,
not that our compiler is correct. -/
namespace ATG.PaperIVBalanced1082
open ATG.TwoSorted FullFormula
open ATG.StandardV0
open PaperIVBalanced1081 PaperIVBalanced1080 PaperIVBalanced1079
open PaperIVBalanced1078 PaperIVBalanced1077
open PaperI.NativeFormula ATGPaperIIIModEntail

abbrev StdRankSolver := Nat→Nat→stdCanonical.Str→stdCanonical.Str

def CorrectRankSolver (solve : StdRankSolver) : Prop :=
  ∀ r m (I : stdCanonical.Str),
    Holds stdCanonical (numEnv r m) (fun _=>I) sparseRankOnly →
    Eval stdCanonical (numEnv r m) (strEnv I (solve r m I)) rankSpec

def solveLOC {n k l w : Nat} (solve : StdRankSolver) (L : LOC n k l w) : Fin n→Bool :=
  PaperIVBalanced1081.LOC.decode L (readFirst (solve ((coordinateList L.system).length-1)
    (PaperIVBalanced1078.canonicalRows L.system).length (canonWord (coefficientWord L.packed))))

theorem rank_solver_solves_LOC {n k l w : Nat} (solve : StdRankSolver)
    (hsolve : CorrectRankSolver solve) (L : LOC n k l w) : L.optimal (solveLOC solve L) := by
  let r:=(coordinateList L.system).length-1
  let m:=(PaperIVBalanced1078.canonicalRows L.system).length
  let I:=canonWord (coefficientWord L.packed)
  let W:=solve r m I
  have hfeas : Holds stdCanonical (numEnv r m) (fun _=>I) sparseRankOnly := loc_literal_sparse_totality L
  have hW : Eval stdCanonical (numEnv r m) (strEnv I W) rankSpec :=
    hsolve r m I hfeas
  obtain ⟨W0,hW0⟩:=hfeas
  change Eval stdCanonical (numEnv r m) (push W0 (fun _=>I))
    (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseRankSpec) at hW0
  rw [eval_subBound,substEnv stdCanonical I W0] at hW0
  have h1 : Eval stdCanonical (numEnv r m) (strEnv I I) sparseInput :=
    (sparseInput_independent stdCanonical (numEnv r m) I W0 I).mp hW0.1
  have hs : Eval stdCanonical (numEnv r m) (strEnv I W) sparseInput :=
    (sparseInput_independent stdCanonical (numEnv r m) I I W).mp h1
  exact loc_literal_sparse_decodes L W ⟨hs,hW⟩

def sourceD (n k l w : Nat) : Nat := 1+n+(k+l+l)+2+9*w+4*n
def sourceM (n k l w : Nat) : Nat := n+(k+l+l)+2+9*w+5*n

theorem finite_output_bounds {n k l w : Nat} (L : LOC n k l w) :
    (coordinateList L.system).length≤sourceD n k l w+3*sourceM n k l w ∧
    (PaperIVBalanced1078.canonicalRows L.system).length≤4*sourceM n k l w := by
  have h:=gate_compiler_bounds (indexedRows L.program L.candidate L.candidateCost L.currentCost)
  have h1 := h.1
  have h2 := h.2.1
  change (coordinateList L.system).length≤(allocatedWires n (k+l+l) w).length+
    3*(allocatedRows L.program L.candidate L.candidateCost L.currentCost).length at h1
  change (PaperIVBalanced1078.canonicalRows L.system).length≤
    4*(allocatedRows L.program L.candidate L.candidateCost L.currentCost).length at h2
  constructor
  · calc
      _ ≤ (allocatedWires n (k+l+l) w).length+
          3*(allocatedRows L.program L.candidate L.candidateCost L.currentCost).length := h1
      _ = _ := by rw [allocatedWires_length,allocatedRows_length]; rfl
  · calc
      _ ≤ 4*(allocatedRows L.program L.candidate L.candidateCost L.currentCost).length := h2
      _ = _ := by rw [allocatedRows_length]; rfl

theorem finite_coefficient_size {n k l w : Nat} (L : LOC n k l w) :
    (coefficientWord L.packed).length≤
      4*sourceM n k l w*3*(sourceD n k l w+3*sourceM n k l w)*
        (sourceD n k l w+3*sourceM n k l w)+1 := by
  rw [coefficientWord_length]
  unfold total
  have h:=finite_output_bounds L
  exact Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 3 h.2) h.1) h.1)

theorem finite_witness_size {n k l w : Nat} (L : LOC n k l w) (W : stdCanonical.Str)
    (hW : Eval stdCanonical
      (numEnv ((coordinateList L.system).length-1) (PaperIVBalanced1078.canonicalRows L.system).length)
      (strEnv (canonWord (coefficientWord L.packed)) W) sparseRankSpec) :
    W.val.length≤(sourceD n k l w+3*sourceM n k l w)*
      (sourceD n k l w+3*sourceM n k l w)+1 := by
  have hl := ((matrixLayout_semantics _ _ _).mp hW.2.2.1).1
  change Nat.le W.val.length (((coordinateList L.system).length-1+1)*
    ((coordinateList L.system).length-1+1)+1) at hl
  have hp:=coordinateList_pos L.system (allocWire_pos n (k+l+l) w)
  rw [show (coordinateList L.system).length-1+1=(coordinateList L.system).length by omega] at hl
  have hb:=(finite_output_bounds L).1
  exact Nat.le_trans hl (Nat.succ_le_succ (Nat.mul_le_mul hb hb))

end ATG.PaperIVBalanced1082
