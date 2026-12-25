import PaperIVBalancedRows1079
import PaperIVBalancedFinal1078

/-! Actual dense coefficient-word serialization of the three-slot
finite systems from C1078. The final marker lies beyond all slots.
The model formula reads the exact coefficient bit at each literal
row/slot/pair address, not an external semantic relation. -/
namespace ATG.PaperIVBalanced1079
open ATG.TwoSorted
open PaperI.NativeFormula ATGPaperIIIModEntail
open PaperIVBalanced1077

def code (d k slot i j : Nat) : Nat := ((k*3+slot)*d+i)*d+j
def total (d m : Nat) : Nat := m*3*d*d

theorem code_injective {d k k' t t' i i' j j' : Nat} (hd : 0<d)
    (ht : t<3) (ht' : t'<3) (hi : i<d) (hi' : i'<d)
    (hj : j<d) (hj' : j'<d) (h : code d k t i j=code d k' t' i' j') :
    k=k' ∧ t=t' ∧ i=i' ∧ j=j' := by
  obtain ⟨h1,hj⟩:=ATGPaperIIIModEntail.rect_unique d _ _ j j' hd hj hj' h
  obtain ⟨h2,hi⟩:=ATGPaperIIIModEntail.rect_unique d _ _ i i' hd hi hi' h1
  obtain ⟨hk,ht⟩:=ATGPaperIIIModEntail.rect_unique 3 _ _ t t' (by decide) ht ht' h2
  exact ⟨hk,ht,hi,hj⟩

theorem code_bound {d m k t i j : Nat} (hk : k<m) (ht : t<3) (hi : i<d) (hj : j<d) :
    code d k t i j<total d m := by
  have h1 : k*3+t < m*3 := by
    have h:=ATGPaperIIIModEntail.rect_bound 3 k (m-1) t (by omega) ht
    simpa [show m-1+1=m by omega] using h
  have h2 : (k*3+t)*d+i < (m*3)*d := by
    have h:=ATGPaperIIIModEntail.rect_bound d (k*3+t) (m*3-1) i (by omega) hi
    simpa [show m*3-1+1=m*3 by omega] using h
  have h3:=ATGPaperIIIModEntail.rect_bound d ((k*3+t)*d+i) (m*3*d-1) j (by omega) hj
  simpa [code,total,show m*3*d-1+1=m*3*d by omega] using h3

def coefficientWord {d m : Nat} (R : System (Fin d) m) : List Bool :=
  List.ofFn (fun u : Fin (total d m+1) =>
    decide (u.val=total d m ∨
      ∃ k : Fin m, ∃ t : Fin 3, ∃ i j : Fin d,
        R k t=some (i,j) ∧ u.val=code d k.val t.val i.val j.val))

theorem coefficientWord_length {d m : Nat} (R : System (Fin d) m) :
    (coefficientWord R).length=total d m+1 := by simp [coefficientWord]

theorem coefficientWord_exact {d m : Nat} (R : System (Fin d) m)
    (k : Fin m) (t : Fin 3) (i j : Fin d) :
    (coefficientWord R).getD (code d k.val t.val i.val j.val) false=true ↔
      R k t=some (i,j) := by
  have hbound := code_bound k.isLt t.isLt i.isLt j.isLt
  unfold coefficientWord List.getD
  rw [List.getElem?_ofFn, dif_pos (by omega)]
  simp only [Option.getD_some,decide_eq_true_eq]
  constructor
  · rintro (hbad|⟨k',t',i',j',hR,hcode⟩)
    · omega
    · obtain ⟨hk,ht,hi,hj⟩:=code_injective (Nat.zero_lt_of_lt i.isLt) t.isLt t'.isLt i.isLt i'.isLt j.isLt j'.isLt hcode
      have hk' : k=k':=Fin.ext hk
      have ht' : t=t':=Fin.ext ht
      have hi' : i=i':=Fin.ext hi
      have hj' : j=j':=Fin.ext hj
      simpa [hk',ht',hi',hj'] using hR
  · intro h
    exact Or.inr ⟨k,t,i,j,h,rfl⟩

theorem coefficientWord_marker {d m : Nat} (R : System (Fin d) m) :
    (coefficientWord R).getD (total d m) false=true := by
  unfold coefficientWord List.getD
  rw [List.getElem?_ofFn,dif_pos (by omega)]
  simp

def vectorWord {d : Nat} (x : Fin d→Bool) : List Bool := List.ofFn x ++ [true]

theorem vectorWord_exact {d : Nat} (x : Fin d→Bool) (i : Fin d) :
    (vectorWord x).getD i.val false=x i := by
  unfold vectorWord List.getD
  rw [List.getElem?_append_left (by simpa using i.isLt),List.getElem?_ofFn,dif_pos i.isLt]
  rfl

theorem vectorWord_marker {d : Nat} (x : Fin d→Bool) :
    (vectorWord x).getD d false=true := by
  unfold vectorWord List.getD
  rw [List.getElem?_append_right (by simp)]
  simp

end ATG.PaperIVBalanced1079
