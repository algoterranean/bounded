import PaperIVCountingMask1088
namespace ATG.PaperIVCounting1088
open ATG.PaperIVBalanced1079

/-- Actual forward scan of a typed circuit. A gate is evaluated once
and appended to the already computed prefix. Prior gate reads are list
lookups, not recursive evaluation of its fanin subcircuits. -/
def gateScan {n k : Nat} (G : Program n k) (a : Fin n→Bool) : Nat → List Bool
  | 0 => []
  | i+1 =>
    let old := gateScan G a i
    if h:i<k then
      old ++ [(G ⟨i,h⟩).eval true
        (fun j => match j with | .inl j => a j | .inr j => old.getD j.val false)]
    else old

theorem gateScan_length {n k : Nat} (G : Program n k) (a : Fin n→Bool)
    (i : Nat) (hi : i ≤ k) : (gateScan G a i).length=i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i<k := by omega
    simp [gateScan,h,ih (by omega)]

theorem gateScan_exact {n k : Nat} (G : Program n k) (a : Fin n→Bool)
    (i : Nat) (hi : i ≤ k) (j : Fin k) (hj : j.val < i) :
    (gateScan G a i).getD j.val false=evalGate G true a j := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    have h : i<k := by omega
    have hl := gateScan_length G a i (by omega)
    simp only [gateScan,dif_pos h]
    by_cases hji : j.val < i
    · rw [List.getD_append _ _ _ _ (by rwa [hl])]
      exact ih (by omega) j hji
    · have he : j.val=i := by omega
      have hlast : j.val=(gateScan G a i).length := he.trans hl.symm
      rw [List.getD_append_right _ _ _ _ (by omega),← hlast,Nat.sub_self,List.getD_cons_zero]
      have hj' : j=⟨i,h⟩ := Fin.ext he
      subst j
      rw [evalGate]
      congr 1
      funext v
      cases v with
      | inl v => rfl
      | inr v => exact ih (by omega) ⟨v.val,v.isLt.trans h⟩ v.isLt

def scanOutput {n k : Nat} (G : Program n k) (a : Fin n→Bool) : Wire n k→Bool
  | .inl none => true
  | .inl (some j) => a j
  | .inr i => (gateScan G a k).getD i.val false

theorem scanOutput_exact {n k : Nat} (G : Program n k) (a : Fin n→Bool) (out : Wire n k) :
    scanOutput G a out=valuation G true a out := by
  cases out with
  | inl j => cases j <;> rfl
  | inr i => exact gateScan_exact G a k (Nat.le_refl _) i i.isLt

/-- The actual serialized full satisfying assignment is produced by the
same forward scan, with a fixed chart bit and the original input. -/
def scanWitness {n k : Nat} (G : Program n k) (a : Fin n→Bool) : List Bool :=
  let rows := gateScan G a k
  List.ofFn (fun i : Fin (n+k+1) =>
    match fromVar i with
    | .inl none => true
    | .inl (some j) => a j
    | .inr j => rows.getD j.val false)

theorem scanWitness_exact {n k : Nat} (G : Program n k) (a : Fin n→Bool) :
    scanWitness G a=satCircuitWitness G a := by
  apply congrArg List.ofFn
  funext i
  exact scanOutput_exact G a (fromVar i)

theorem scanWitness_length {n k : Nat} (G : Program n k) (a : Fin n→Bool) :
    (scanWitness G a).length=n+k+1 := by
  rw [scanWitness_exact,satCircuitWitness_length]

#print axioms gateScan_length
#print axioms gateScan_exact
#print axioms scanOutput_exact
#print axioms scanWitness_exact
#print axioms scanWitness_length
end ATG.PaperIVCounting1088
