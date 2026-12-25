import PaperIVPhysicalHeader1091

namespace ATG.PaperIVPhysical1091
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVCoordinate1088 ATG.PaperIVCoordinate1087

theorem halted_fixed {n : Nat} (M : TM n) (c : Config n) (h:c.state=.halted .accept)
    (t : Nat) : steps M c t=c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps_succ,ih]; exact halted_stays ⟨_,h⟩

/-- Correct accept/reject state after a linear clock on every raw bit
stream. A header is complete precisely when three delimiters occur;
this deliberately does not assert anything yet about payload validity. -/
theorem header_decision (q : Fin 3) (L : List Symbol) (xs : List Bool) :
    (steps headerMachine (headerStart q L xs) (xs.length+1)).state=
      if 3-q.val≤xs.count false then .halted .accept else .halted .reject := by
  induction xs generalizing q L with
  | nil =>
    have h : ¬3-q.val≤([] : List Bool).count false := by simp; omega
    rw [if_neg h]
    exact congrArg Config.state (step_blank q L)
  | cons b xs ih =>
    rw [List.length_cons,show xs.length+1+1=1+(xs.length+1) by omega,
      steps_add headerMachine _ 1 (xs.length+1)]
    change (steps headerMachine (step headerMachine (headerStart q L (b::xs))) (xs.length+1)).state = _
    cases b
    · rw [step_zero]
      by_cases hq:q.val+1<3
      · rw [dif_pos hq,ih]
        simp only [List.count_cons_self]
        have hh : (3-(⟨q.val+1,hq⟩ : Fin 3).val≤xs.count false) ↔
            (3-q.val≤xs.count false+1) := by simp; omega
        rw [if_congr hh rfl rfl]
      · rw [dif_neg hq,halted_fixed _ _ rfl]
        simp only [List.count_cons_self]
        rw [if_pos (by omega)]
    · rw [step_one,ih]
      simp

theorem header_raw_clock (xs : List Bool) :
    (steps headerMachine (initConfig headerMachine xs) (xs.length+1)).state=
      if 3≤xs.count false then .halted .accept else .halted .reject := by
  simpa [init_eq] using header_decision 0 [] xs

/-- The raw parser's three successful unary reads coincide with the
actual native prefix-machine tape, including the exact cursor and all
physical delimiters and payload cells. -/
theorem actual_parsed_headers (raw x y z : List Bool) (N k s : Nat)
    (hN : readUnary raw=some (N,x)) (hk : readUnary x=some (k,y))
    (hs : readUnary y=some (s,z)) :
    steps headerMachine (initConfig headerMachine raw) (N+k+s+3)=
      ⟨.halted .accept,tapeAt (markedUnary N++markedUnary k++markedUnary s).reverse
         (z.map bitToSymbol)⟩ ∧ N+k+s+3≤raw.length := by
  have hraw := readUnary_sound raw N x hN
  have hx := readUnary_sound x k y hk
  have hy := readUnary_sound y s z hs
  rw [hx,hy] at hraw
  rw [hraw]
  constructor
  · simpa [List.append_assoc] using scan_three_headers N k s z
  · simp [unary]; omega

#print axioms halted_fixed
#print axioms header_decision
#print axioms header_raw_clock
#print axioms actual_parsed_headers
end ATG.PaperIVPhysical1091
