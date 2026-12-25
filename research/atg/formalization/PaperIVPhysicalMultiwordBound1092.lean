import PaperIVPhysicalMultiwordLoop1092
namespace ATG.PaperIVPhysical1092
open PNP.TM ATG.PaperIVPhysical1091

def rowBound (t k j n : Nat) :=
  k*(2*(t+n*k)+2*k+7)+4*(t+n*k)+4*k+2*(j+n)+15

theorem budget_step_bound (t k j n : Nat) :
    lastTicks t k j≤rowBound t k j (n+1) := by
  have hd := debitTicks_bound t 0 k
  have hn : t+k≤t+(n+1)*k := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h1 : k*(2*(t+k)+2*(0+k)+7)≤k*(2*(t+(n+1)*k)+2*k+7) :=
    Nat.mul_le_mul_left k (by omega)
  unfold lastTicks takeTicks rowBound
  omega

theorem rowsBudget_bound (t k j n : Nat) :
    rowsBudget t k j n≤n*rowBound t k j n+1 := by
  induction n generalizing t j with
  | zero => simp [rowsBudget]
  | succ n ih =>
    have h := ih (t+k) (j+1)
    have he : rowBound (t+k) k (j+1) n=rowBound t k j (n+1) := by
      unfold rowBound
      rw [Nat.add_mul,Nat.one_mul]
      have h1 : t+k+n*k=t+(n*k+k) := by omega
      have h2 : j+1+n=j+(n+1) := by omega
      rw [h1,h2]
    rw [he] at h
    have hl := budget_step_bound t k j n
    rw [rowsBudget,Nat.add_mul,Nat.one_mul]
    omega

theorem rows_length (rows : List (List Bool)) (k : Nat)
    (h:∀ w∈rows,w.length=k) : (rows.flatMap id).length=rows.length*k := by
  induction rows with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons,id_eq,List.length_append,List.length_cons]
    rw [h w (by simp),ih (by intro z hz; exact h z (by simp [hz])),Nat.add_mul,Nat.one_mul]
    omega

def parserSize (n k : Nat) := n*k+n+k+3

theorem parserBudget_cubic (n k : Nat) :
    rowsBudget 0 k 0 n≤100*(parserSize n k+1)^3 := by
  let L := parserSize n k+1
  have hn : n≤L := by unfold L parserSize; omega
  have hk : k≤L := by unfold L parserSize; omega
  have hp : n*k≤L := by unfold L parserSize; omega
  have hL : 1≤L := by unfold L parserSize; omega
  have h1 : k*(2*(0+n*k)+2*k+7)≤L*(4*L+7) := Nat.mul_le_mul hk (by omega)
  have hb : rowBound 0 k 0 n≤L*(4*L+7)+10*L+15 := by
    unfold rowBound
    omega
  have h := rowsBudget_bound 0 k 0 n
  have h2 := Nat.mul_le_mul hn hb
  have h3 : L*(L*(4*L+7)+10*L+15)+1≤100*L^3 := by
    have hsq : 1≤L^2 := Nat.one_le_pow _ _ hL
    nlinarith [Nat.le_mul_of_pos_right L (show 0<L by omega),Nat.le_mul_of_pos_right (L*L) (show 0<L by omega)]
  exact le_trans h (le_trans (Nat.add_le_add_right h2 1) h3)

/-- Actual physical acceptance with a uniform cubic transition bound
in the size of the prepared unary-count + unary-width + raw payload
representation. No parameter is hidden in a state table. -/
theorem row_loop_polynomial (L : List Symbol) (k : Nat) (rows : List (List Bool))
    (hne:rows≠[]) (hw:∀ w∈rows,w.length=k) :
    ∃ s≤100*(parserSize rows.length k+1)^3,
      steps rowLoop (rowStart L rows.length 0 k [] (rows.flatMap id)) s=
        ⟨.halted .accept,lastTape L (rows.length-1) k (rows.flatMap id) []⟩ := by
  obtain ⟨s,hs,he⟩ := row_loop_complete L 0 k [] rows hne hw
  exact ⟨s,le_trans hs (parserBudget_cubic _ _),by simpa using he⟩

#print axioms rowsBudget_bound
#print axioms rows_length
#print axioms parserBudget_cubic
#print axioms row_loop_polynomial
end ATG.PaperIVPhysical1092
