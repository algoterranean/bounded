import PaperIVPhysicalMultiwordShort1093
namespace ATG.PaperIVPhysical1093
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPhysical1091 ATG.PaperIVPhysical1092

theorem debitTicks_succ_mono (t j n : Nat) :
    debitTicks t j n≤debitTicks t j (n+1) := by
  induction n generalizing t j with
  | zero => simp [debitTicks]
  | succ n ih =>
    have h := ih (t+1) (j+1)
    change 2*t+2*j+7+debitTicks (t+1) (j+1) n ≤ 2*t+2*j+7+debitTicks (t+1) (j+1) (n+1)
    omega

theorem debitTicks_mono (t j : Nat) : Monotone (debitTicks t j) :=
  monotone_nat_of_le_succ (debitTicks_succ_mono t j)

theorem shortTicks_bound (t k j z : Nat) (h:z<k) :
    shortTicks t z≤lastTicks t k j := by
  have hd := debitTicks_mono t 0 (Nat.le_of_lt h)
  unfold shortTicks lastTicks takeTicks
  omega

/-- The same actual 22-state loop rejects arbitrary insufficient
payload, at a polynomial clock. For full initial words the existing
native restart is used; the first incomplete word takes the actual
blank transition and propagates reject through the loop. -/
theorem row_loop_short_many (L : List Symbol) (j k n : Nat) (taken raw : List Bool)
    (hraw:raw.length<(n+1)*k) :
    ∃ s≤rowsBudget taken.length k j (n+1),
      (steps rowLoop (rowStart L (n+1) j k taken raw) s).state=.halted .reject := by
  induction n generalizing taken raw j with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at hraw
    exact ⟨shortTicks taken.length raw.length,
      by rw [rowsBudget]; have h:=shortTicks_bound taken.length k j raw.length hraw; omega,
      row_loop_current_short L 1 j k taken raw hraw⟩
  | succ n ih =>
    by_cases hs:raw.length<k
    · exact ⟨shortTicks taken.length raw.length,
        by rw [rowsBudget]; have h:=shortTicks_bound taken.length k j raw.length hs; omega,
        row_loop_current_short L (n+1+1) j k taken raw hs⟩
    · let part := raw.take k
      let rest := raw.drop k
      have hp : part.length=k := by simp [part,Nat.min_eq_left (by omega : k≤raw.length)]
      have he : raw=part++rest := (List.take_append_drop k raw).symm
      have hl : rest.length<(n+1)*k := by
        rw [he,List.length_append,hp] at hraw
        rw [show n+1+1=n+1+1 by rfl,Nat.add_mul,Nat.one_mul] at hraw
        omega
      have hm := row_body_more L n j taken part rest
      rw [hp,←he] at hm
      obtain ⟨s,hs',ht⟩ := row_loop_restart (rowStart L (n+2) j k taken raw) rfl
        (moreTicks taken.length k j) (by rw [hm])
      rw [hm] at ht
      obtain ⟨u,hu,hr⟩ := ih (j+1) (taken++part) rest hl
      refine ⟨s+u,?_,?_⟩
      · rw [rowsBudget]
        simp only [List.length_append,hp] at hu
        have hx : moreTicks taken.length k j≤lastTicks taken.length k j := by unfold moreTicks lastTicks; omega
        omega
      · rw [show n+1+1=n+2 by omega,steps_add,ht]
        exact hr

theorem row_loop_short_polynomial (L : List Symbol) (n k : Nat) (raw : List Bool)
    (hn:0<n) (hraw:raw.length<n*k) :
    ∃ s≤100*(parserSize n k+1)^3,
      (steps rowLoop (rowStart L n 0 k [] raw) s).state=.halted .reject := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  obtain ⟨s,hs,h⟩ := row_loop_short_many L 0 k m [] raw hraw
  exact ⟨s,le_trans hs (parserBudget_cubic _ _),h⟩

#print axioms debitTicks_mono
#print axioms shortTicks_bound
#print axioms row_loop_short_many
#print axioms row_loop_short_polynomial
end ATG.PaperIVPhysical1093
