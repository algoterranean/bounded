import PaperIVirtualWordSyntax
import PaperINativeFormula
import PaperII

/-! Concrete unary pair projection in the literal bounded syntax.
No virtual string is materialized by this operation. -/
namespace PaperI.VirtualWordSyntax
open ATG.TwoSorted ATG.PaperII ATG.PaperII.RawParser PaperI.NativeFormula PaperI.Native
noncomputable section
set_option maxHeartbeats 1000000

def pairedView : Words where
  length d j := .add (.var (if j=0 then d else d+1)) .one
  bit d j i :=
    let n : NTerm:=.var d
    let m : NTerm:=.var (if j=0 then d else d+1)
    let off : NTerm:=if j=0 then .add n .one else .add (.add n .one) n
    .or (.eq i m) (.and (.and (.le i m) (.not (.eq i m))) (.bit (.add off i) 0))
  equal _ _ _ := .falsum

theorem pair_first_data (F a : Bits) (i : Nat) (hi : i<F.length) :
    (pairEncode F a).getD (F.length+1+i) false=F.getD i false := by
  unfold pairEncode
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append,List.length_append,List.length_replicate,List.length_singleton]
  have h1 : F.length+1+i<F.length+1+F.length := by omega
  have h2 : F.length+1+i<F.length+1+F.length+a.length := by omega
  have h3 : ¬F.length+1+i<F.length+1 := by omega
  rw [if_pos h2,if_pos h1,if_neg h3]
  congr 2
  omega

theorem pair_second_data (F a : Bits) (i : Nat) (hi : i<a.length) :
    (pairEncode F a).getD (F.length+1+F.length+i) false=a.getD i false := by
  unfold pairEncode
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append,List.length_append,List.length_replicate,List.length_singleton]
  have h1 : F.length+1+F.length+i<F.length+1+F.length+a.length := by omega
  have h2 : ¬F.length+1+F.length+i<F.length+1+F.length := by omega
  rw [if_pos h1,if_neg h2]
  congr 2
  omega

theorem marked_bit_view (w : Bits) (i : Nat) :
    (mark w).getD i false=true ↔ i=w.length ∨ i<w.length∧w.getD i false=true := by
  unfold mark
  simp [List.getD_eq_getElem?_getD,List.getElem?_append]
  by_cases hi:i<w.length
  · simp [hi,show i≠w.length by omega]
  · simp [hi]
    have h : i-w.length=0↔i=w.length := by omega
    rw [←h]
    cases he:i-w.length <;> simp

theorem pairedView_eval (F a : Bits) (p : Formula) (hp : noStringEquality p)
    (d : Nat) (n : NEnv listModel)
    (hn : n d=F.length) (hm : n (d+1)=a.length) :
    Eval listModel n (fun _=>pairEncode F a) (virtFormula pairedView d p)↔
      Eval listModel n (fun j=>if j=0 then mark F else mark a) p := by
  let R (d : Nat) (n : NEnv listModel) := n d=F.length∧n (d+1)=a.length
  apply virtual_eval_noeq listModel pairedView _ _ R _ _ _ p hp d n ⟨hn,hm⟩
  · intro d n h x
    exact h
  · intro d n j h
    by_cases hj:j=0
    · simpa [pairedView,evalTerm,listModel,hj,mark] using h.1
    · simpa [pairedView,evalTerm,listModel,hj,mark] using h.2
  · intro d n j t h
    let i : Nat:=evalTerm listModel n (fun _=>pairEncode F a) t
    by_cases hj:j=0
    · simp only [pairedView,hj,if_true,Eval,evalTerm]
      change (i=n d ∨ ((i≤n d∧i≠n d)∧(pairEncode F a).getD ((show Nat from n d)+1+i) false=true))↔
        listModel.bit i (mark F)
      rw [h.1]
      change _↔(mark F).getD i false=true
      rw [marked_bit_view]
      by_cases hi:i<F.length
      · rw [pair_first_data F a i hi]
        simp [Nat.lt_iff_le_and_ne]
      · have hn : ¬(i≤F.length∧i≠F.length) := by omega
        simp [hi,hn]
    · simp only [pairedView,hj,if_false,Eval,evalTerm]
      change (i=n (d+1) ∨ ((i≤n (d+1)∧i≠n (d+1))∧(pairEncode F a).getD ((show Nat from n d)+1+(show Nat from n d)+i) false=true))↔
        listModel.bit i (mark a)
      rw [h.1,h.2]
      change _↔(mark a).getD i false=true
      rw [marked_bit_view]
      by_cases hi:i<a.length
      · rw [pair_second_data F a i hi]
        simp [Nat.lt_iff_le_and_ne]
      · have hn : ¬(i≤a.length∧i≠a.length) := by omega
        simp [hi,hn]

#print axioms pair_first_data
#print axioms pair_second_data
#print axioms marked_bit_view
#print axioms pairedView_eval
end
end PaperI.VirtualWordSyntax
