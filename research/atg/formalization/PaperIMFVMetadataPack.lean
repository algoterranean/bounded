import PaperIMFVHostParameters

/-! Finite path-residue metadata fits one bounded number. Base-four
digits encode the successive residue values; the bit count is logarithmic
in the dyadic source length. Each digit is read by the actual bounded
numeric power graph from PathDigit. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 1500000

def packDigits (B : Nat) : List Nat→Nat
  | []=>0
  | a::as=>a+B*packDigits B as

theorem packDigits_bound (B : Nat) (D : List Nat) (hB:0<B) (hD:∀ a∈D,a<B) :
    packDigits B D<B^D.length := by
  induction D with
  | nil=>simp [packDigits]
  | cons a as ih=>
    have ha:=hD a (by simp)
    have htail:=ih (fun x hx=>hD x (by simp [hx]))
    simp only [packDigits,List.length_cons,pow_succ]
    calc
      a+B*packDigits B as < B+B*packDigits B as := by omega
      _=B*(packDigits B as+1) := by ring
      _≤B*B^as.length := Nat.mul_le_mul_left _ (by omega)
      _=B^as.length*B := Nat.mul_comm _ _

theorem packDigits_digit (B : Nat) (D : List Nat) (hB:0<B) (hD:∀ a∈D,a<B)
    (i : Nat) (hi:i<D.length) : packDigits B D/B^i%B=D.getD i 0 := by
  induction D generalizing i with
  | nil=>simp at hi
  | cons a as ih=>
    have ha:=hD a (by simp)
    cases i with
    | zero=>
      simp only [packDigits,pow_zero,Nat.div_one,List.getD_cons_zero]
      rw [Nat.add_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
    | succ i=>
      have hi':i<as.length := by simp at hi;omega
      simp only [packDigits,pow_succ,List.getD_cons_succ]
      rw [Nat.mul_comm (B^i) B,←Nat.div_div_eq_div_mul,Nat.add_comm,
        Nat.mul_add_div hB,Nat.div_eq_of_lt ha,Nat.add_zero]
      exact ih (fun x hx=>hD x (by simp [hx])) i hi'

def stateDigits (h : Nat) (r : Fin (h+1)→Nat) : List Nat := List.ofFn r

def packedResidues (h : Nat) (r : Fin (h+1)→Nat) : Nat := packDigits 4 (stateDigits h r)

theorem packedResidues_bound (h : Nat) (r : Fin (h+1)→Nat) (hr:∀ i,r i<4) :
    packedResidues h r<4*(2^h)^2 := by
  have hD:∀ x∈stateDigits h r,x<4 := by
    intro x hx
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
    exact hr i
  have ht:=packDigits_bound 4 (stateDigits h r) (by decide) hD
  have he:(stateDigits h r).length=h+1 := by simp [stateDigits]
  rw [he,pow_succ,show (4:Nat)^h=(2^h)^2 by rw [←pow_mul,show h*2=2*h by omega,pow_mul];rfl] at ht
  exact ht.trans_eq (Nat.mul_comm _ _)

theorem packedResidues_digit (h : Nat) (r : Fin (h+1)→Nat) (hr:∀ i,r i<4)
    (i : Fin (h+1)) : packedResidues h r/2^(2*i.val)%4=r i := by
  have hD:∀ x∈stateDigits h r,x<4 := by
    intro x hx
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx
    exact hr j
  have hi:i.val<(stateDigits h r).length := by simp [stateDigits]
  have ht:=packDigits_digit 4 (stateDigits h r) (by decide) hD i.val hi
  rw [show (4:Nat)^i.val=2^(2*i.val) by rw [pow_mul];rfl] at ht
  have hget:(stateDigits h r).getD i.val 0=r i := by
    unfold stateDigits
    rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn]
    simp [i.isLt]
  rw [hget] at ht
  exact ht

theorem packedResidues_literal (h : Nat) (r : Fin (h+1)→Nat) (hr:∀ i,r i<4)
    (i : Fin (h+1)) (s : SEnv listModel) :
    Eval listModel (digitEnv (4*(2^h)^2) (packedResidues h r) (2*i.val) (r i)) s (digitGraph 4) := by
  apply (digit_graph_exact 4 _ _ _ _ (by decide) _).mpr
  refine ⟨?_,(packedResidues_digit h r hr i).symm⟩
  have he:2*i.val≤2*h := by omega
  have hh:=Nat.pow_le_pow_right (by decide:0<2) he
  have h2:2^(2*h)=(2^h)^2 := by rw [show 2*h=h*2 by omega,pow_mul]
  rw [h2] at hh
  exact hh.trans (by omega)

#print axioms packDigits_bound
#print axioms packDigits_digit
#print axioms packedResidues_bound
#print axioms packedResidues_digit
#print axioms packedResidues_literal
end
end PaperI.MFV
