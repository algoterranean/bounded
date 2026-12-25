import PNP.Intuitionistic.ThreeSymbolMachine

/-! Every valid frozen machine code has an ordinary finite three-symbol
program with exactly the same executions. Rows are decoded arithmetically;
no arbitrary function is added to the transition language. -/
namespace PNP.Intuitionistic.SATArithmetic.MachineDecoding

theorem row_fields {table n i : Nat} (h : ValidRow table n i) :
    let r := tableField table n i
    r / 16 ≤ n + 1 ∧ r / 4 % 4 ≤ 2 ∧ r % 4 ≤ 2 ∧
      r = rowCode (r / 16) (r / 4 % 4) (r % 4) := by
  obtain ⟨_, _, q, w, d, hq, hw, hd, he⟩ := h
  have hh := rowCode_decode q w d hw hd
  simp only [he, hh.1, hh.2.1, hh.2.2]
  exact ⟨hq, hw, hd, trivial⟩

def instruction (table n : Nat) (rows : ∀ i, i < 3 * n → ValidRow table n i)
    (i : Fin (3 * n)) : Instruction n :=
  let h := row_fields (rows i.val i.isLt)
  ⟨⟨tableField table n i.val / 16, by have := h.1; omega⟩,
    ⟨tableField table n i.val / 4 % 4, by have := h.2.1; omega⟩,
    ⟨tableField table n i.val % 4, by have := h.2.2.1; omega⟩⟩

theorem instruction_code (table n : Nat) (rows : ∀ i, i < 3 * n → ValidRow table n i)
    (i : Fin (3 * n)) : (instruction table n rows i).code = tableField table n i.val :=
  (row_fields (rows i.val i.isLt)).2.2.2.symm

def program {e n start table : Nat} (header : Header e n start table)
    (rows : ∀ i, i < 3 * n → ValidRow table n i) : Program n :=
  ⟨⟨start - 2, by have := header.2.2.1; have := header.2.2.2.1; omega⟩,
    instruction table n rows⟩

/-- The arithmetic table need not be re-encoded to prove semantic identity. -/
def Represents {n : Nat} (p : Program n) (e : Nat) : Prop :=
  ValidMachine e ∧ ∃ table, Header e n (p.start.val + 2) table ∧
    ∀ i : Fin (3 * n), tableField table n i.val = (p.transition i).code

theorem program_represents {e n start table : Nat} (header : Header e n start table)
    (rows : ∀ i, i < 3 * n → ValidRow table n i) : Represents (program header rows) e := by
  refine ⟨⟨n, start, table, header, rows⟩, table, ?_, fun i => (instruction_code table n rows i).symm⟩
  have hstart : (program header rows).start.val + 2 = start := by
    have := header.2.2.1
    change start - 2 + 2 = start
    omega
  rw [hstart]
  exact header

theorem exists_program {e : Nat} (h : ValidMachine e) : ∃ n, ∃ p : Program n, Represents p e := by
  obtain ⟨n, start, table, hh, hr⟩ := h
  exact ⟨n, program hh hr, program_represents hh hr⟩

theorem Represents.step {n e : Nat} {p : Program n} (h : Represents p e) (c : Config3 n) :
    MachineStep e c.code (p.step c).code := by
  obtain ⟨hv, table, hh, fields⟩ := h
  refine Or.inr ⟨hv, n, p.start.val + 2, table, c.state.val,
    c.tape.leftCode, c.tape.rightCode, (p.step c).state.val,
    (p.step c).tape.leftCode, (p.step c).tape.rightCode, hh, rfl, rfl, ?_⟩
  by_cases halt : c.state.val < 2
  · exact Or.inl ⟨by omega, by simp [Program.step, halt]⟩
  · apply Or.inr
    have hq := c.state.isLt
    have hr := c.tape.head.isLt
    let i : Fin (3 * n) := ⟨3 * (c.state.val - 2) + c.tape.head.val, by omega⟩
    let a := p.transition i
    have hs : p.step c = ⟨a.next, c.tape.act a.write a.direction⟩ := by
      simp only [Program.step, dif_neg halt]
      rfl
    rw [hs]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [Tape3.rightCode_mod]; omega
    · rw [Tape3.rightCode_mod, fields i]
      have hw := a.write.isLt
      have hd := a.direction.isLt
      exact ⟨a.write.val, by omega, a.direction.val, by omega, rfl,
        c.tape.action_graph a.write a.direction⟩

theorem Represents.initial {n e : Nat} {p : Program n} (h : Represents p e)
    (x : Nat) (hx : 1 ≤ x) : Initial e x (p.initial x).code := by
  obtain ⟨hv, table, hh, _⟩ := h
  refine ⟨hx, p.start.val + 2, Or.inl ⟨n, table, hh, hv⟩, ?_⟩
  simp only [Program.initial, Config3.code, Tape3.ofList_rightCode, inputSymbols_code]
  rfl

theorem Represents.execution_iff {n e : Nat} {p : Program n} (h : Represents p e)
    (x b time : Nat) (hx : 1 ≤ x) :
    Execution e x b time ↔ b ≤ 1 ∧ (p.run x time).state.val = b := by
  constructor
  · rintro ⟨trace, hi, ⟨hb, L, R, hh⟩, hs⟩
    have he (i : Nat) (hit : i ≤ time) : trace i = (p.run x i).code := by
      induction i with
      | zero => exact hi.unique (h.initial x hx)
      | succ i ih =>
          have hstep := hs i (by omega)
          rw [ih (by omega)] at hstep
          exact hstep.deterministic (h.step (p.run x i))
    have hc := (configCode_inj.mp (hh.symm.trans (he time (Nat.le_refl _)))).1
    exact ⟨hb, hc.symm⟩
  · rintro ⟨hb, hs⟩
    refine ⟨fun i => (p.run x i).code, h.initial x hx,
      ⟨hb, (p.run x time).tape.leftCode, (p.run x time).tape.rightCode, ?_⟩, ?_⟩
    · change configCode (p.run x time).state.val _ _ = _
      rw [hs]
    · intro i _
      exact h.step (p.run x i)

end PNP.Intuitionistic.SATArithmetic.MachineDecoding
