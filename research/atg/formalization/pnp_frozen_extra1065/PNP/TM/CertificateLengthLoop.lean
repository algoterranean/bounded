import PNP.TM.CertificateCredit

/-! A physical certificate scan accepts exactly when the remaining credit
covers all remaining bits. The success contract preserves the entire input
and certificate, and accounts for every spent credit. -/
namespace PNP.TM.CertificateLengthLoop
open PNP.Strings SegmentScan ProductCounter

def embed (q : Fin 27) : Fin 29 := ⟨q.val + 1, by omega⟩
def resume : HaltState → MachineState 29
  | .accept => .running 28
  | .reject => .halted .reject

def machine : TM 29 where
  start := 0
  transition := fun q s =>
    if q.val = 0 then match s with
      | .one | .zero => ⟨.running (embed CertificateCredit.machine.start), s, .stay⟩
      | .mark => ⟨.halted .accept, s, .stay⟩
      | .blank => ⟨.halted .reject, s, .stay⟩
    else if h : q.val < 28 then
      let tr := CertificateCredit.machine.transition ⟨q.val - 1, by omega⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match s with
      | .one | .zero => ⟨.running 0, s, .right⟩
      | _ => ⟨.halted .reject, s, .stay⟩

def cursor := CertificateCredit.atDigits

def budget (size certLength height width : Nat) : Nat :=
  2 * size + 2 * certLength + 2 * height + 2 * width + 17

theorem transition (q : Fin 27) (s : Symbol) : machine.transition (embed q) s =
    ⟨Subroutine.mapState embed resume (CertificateCredit.machine.transition q s).nextState,
      (CertificateCredit.machine.transition q s).write, (CertificateCredit.machine.transition q s).move⟩ := by
  simp [machine, embed, show q.val + 1 < 28 by omega]

theorem dispatch (b : Bool) (input before : BitString) (c : Digits) (older later : List Symbol) :
    steps machine ⟨.running 0, cursor input before c older (bitToSymbol b :: later)⟩ 1 =
      ⟨.running (embed CertificateCredit.machine.start), cursor input before c older (bitToSymbol b :: later)⟩ := by
  cases b <;> rfl

theorem round (b : Bool) (input before : BitString) (c d : Digits) (older later : List Symbol) (hs : Spend c d) :
    ∃ k, k ≤ 2 * input.length + 2 * before.length + 2 * c.width + 2 * c.height + 16 ∧
      steps machine ⟨.running 0, cursor input before c older (bitToSymbol b :: later)⟩ k =
        ⟨.running 0, cursor input (before ++ [b]) d older later⟩ := by
  obtain ⟨a, ha, ht⟩ := CertificateCredit.spend b input before c d older later hs
  obtain ⟨k, hk, hu⟩ := Subroutine.bounded_run CertificateCredit.machine machine embed resume transition _ _ a .accept ht
  change steps machine ⟨.running (embed CertificateCredit.machine.start), cursor input before c older (bitToSymbol b :: later)⟩ k =
    ⟨.running 28, cursor input before d older (bitToSymbol b :: later)⟩ at hu
  have hv := step_right machine 28 (bitToSymbol b) (bitToSymbol b) (.running 0)
    ((before.map bitToSymbol).reverse ++ .mark :: ((input.map bitToSymbol).reverse ++ .mark ::
      ProductCounter.frame d.outerUsed d.outerRemaining d.innerUsed d.innerRemaining older)) later (by cases b <;> rfl)
  refine ⟨1 + k + 1, by omega, ?_⟩
  rw [steps_add, steps_add, dispatch, hu]
  simpa only [cursor, CertificateCredit.atDigits, CertificateCredit.cursor, List.map_append, List.map_cons,
    List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] using hv

theorem exhausted (b : Bool) (input before : BitString) (c : Digits) (older later : List Symbol)
    (hw : 0 < c.width) (hc : c.credit = 0) :
    ∃ k, k ≤ input.length + before.length + c.width + c.height + 8 ∧
      (steps machine ⟨.running 0, cursor input before c older (bitToSymbol b :: later)⟩ k).state = .halted .reject := by
  obtain ⟨hor, hir⟩ := exhausted_digits c hw hc
  obtain ⟨a, ha, ht⟩ := CertificateCredit.exhausted b input before c.outerUsed c.innerUsed older later
  let cfg := steps CertificateCredit.machine ⟨.running 0, cursor input before c older (bitToSymbol b :: later)⟩ a
  have hc' : cfg = ⟨.halted .reject, cfg.tape⟩ := by
    have h : cfg.state = .halted .reject := by simpa only [cfg, cursor, CertificateCredit.atDigits, hor, hir] using ht
    rw [← h]
  obtain ⟨k, hk, hu⟩ := Subroutine.bounded_run CertificateCredit.machine machine embed resume transition _ _ a .reject hc'
  refine ⟨1 + k, ?_, ?_⟩
  · simp only [Digits.width, Digits.height, hor, hir, Nat.add_zero]
    omega
  · rw [steps_add, dispatch, hu]
    rfl

theorem run (word input before : BitString) (c : Digits) (older later : List Symbol) (certLength height width : Nat)
    (hl : before.length + word.length ≤ certLength) (hh : c.height = height) (hw : c.width = width) (hp : 0 < width) :
    ∃ k, k ≤ (word.length + 1) * budget input.length certLength height width ∧
      (steps machine ⟨.running 0, cursor input before c older (word.map bitToSymbol ++ .mark :: later)⟩ k).state =
        .halted (if word.length ≤ c.credit then .accept else .reject) ∧
      (word.length ≤ c.credit → ∃ d : Digits, d.height = height ∧ d.width = width ∧ d.credit + word.length = c.credit ∧
        (steps machine ⟨.running 0, cursor input before c older (word.map bitToSymbol ++ .mark :: later)⟩ k).tape =
          cursor input (before ++ word) d older (.mark :: later)) := by
  induction word generalizing before c with
  | nil =>
    refine ⟨1, by simp [budget], ?_, ?_⟩
    · simp only [List.length_nil, Nat.zero_le, ↓reduceIte]
      rfl
    · intro _
      exact ⟨c, hh, hw, by simp, by simp only [List.append_nil]; rfl⟩
  | cons b word ih =>
    by_cases hcredit : 0 < c.credit
    · obtain ⟨d, hsp⟩ := available c (by omega) hcredit
      have hdw := hsp.width
      have hdh := hsp.height
      have hdc := hsp.credit
      obtain ⟨a, ha, ht⟩ := round b input before c d older (word.map bitToSymbol ++ .mark :: later) hsp
      obtain ⟨k, hk, hu, hv⟩ := ih (before ++ [b]) d (by simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega) (by omega) (by omega)
      have htime : a ≤ budget input.length certLength height width := by
        simp only [budget]
        simp only [List.length_cons] at hl
        omega
      have hiff : (b :: word).length ≤ c.credit ↔ word.length ≤ d.credit := by simp only [List.length_cons]; omega
      have he : steps machine ⟨.running 0, cursor input before c older ((b :: word).map bitToSymbol ++ .mark :: later)⟩ (a + k) =
          steps machine ⟨.running 0, cursor input (before ++ [b]) d older (word.map bitToSymbol ++ .mark :: later)⟩ k := by
        simp only [List.map_cons, List.cons_append]
        rw [steps_add, ht]
      refine ⟨a + k, ?_, ?_, ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hk ⊢
        omega
      · simp only [he, hu, hiff]
      · intro hs
        obtain ⟨e, heh, hew, hec, het⟩ := hv (hiff.mp hs)
        refine ⟨e, heh, hew, by simp only [List.length_cons]; omega, ?_⟩
        rw [he, het]
        simp only [List.append_assoc, List.singleton_append]
    · have hc : c.credit = 0 := by omega
      obtain ⟨k, hk, ht⟩ := exhausted b input before c older (word.map bitToSymbol ++ .mark :: later) (by omega) hc
      have htime : k ≤ budget input.length certLength height width := by
        simp only [budget]
        simp only [List.length_cons] at hl
        omega
      refine ⟨k, Nat.le_trans htime (Nat.le_mul_of_pos_left _ (by simp)), ?_, ?_⟩
      · simpa only [List.map_cons, List.cons_append, List.length_cons, hc, Nat.not_succ_le_zero, ↓reduceIte] using ht
      · intro hs
        simp only [List.length_cons] at hs
        omega

end PNP.TM.CertificateLengthLoop
