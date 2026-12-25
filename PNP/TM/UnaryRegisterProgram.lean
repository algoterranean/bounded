import PNP.TM.UnaryFieldArithmetic

/-! Compile fixed arithmetic instruction lists to the actual unary-field
machines. Programs and source positions are compile-time data. The compiler
does not add an arbitrary-function operation to the Turing-machine model. -/
namespace PNP.TM.UnaryRegisterProgram

open PNP.Strings PNP.Complexity Tape UnaryFieldOutput

inductive Program : Nat → Type where
  | done : Program n
  | add (source : Fin n) (next : Program n) : Program n
  | offset (value : Nat) (next : Program n) : Program n
  | save (next : Program (n+1)) : Program n

def size : Program n → Nat
  | .done => 1
  | .add source next => UnaryFieldOutput.size ((UnaryFieldOutput.size 10 (n-(source.val+1))+5)+2) source.val+size next
  | .offset value next => UnaryFieldOutput.size (Repeat.size 10 value) n+size next
  | .save next => UnaryFieldOutput.size 11 n+size next

def machine : (p : Program n) → TM (size p)
  | .done => Repeat.done
  | .add source next => seq (UnaryFieldArithmetic.access n source) (machine next)
  | .offset value next => seq (UnaryFieldArithmetic.offset n value) (machine next)
  | .save next => seq (UnaryFieldArithmetic.save n) (machine next)

def eval : Program n → List Nat → Nat → List Nat × Nat
  | .done, fields, index => (fields,index)
  | .add source next, fields, index => eval next fields (index+UnaryFieldArithmetic.lookup fields source.val)
  | .offset value next, fields, index => eval next fields (index+value)
  | .save next, fields, index => eval next (fields ++ [index]) 0

def space : Program n → List Nat → Nat → Nat
  | .done, _, _ => 0
  | .add source next, fields, index => UnaryFieldArithmetic.lookup fields source.val+
      space next fields (index+UnaryFieldArithmetic.lookup fields source.val)
  | .offset value next, fields, index => value+space next fields (index+value)
  | .save next, fields, index => 1+space next (fields ++ [index]) 0

def runtime : Program n → List Nat → Nat → Nat → Nat
  | .done, _, _, _ => 1
  | .add source next, fields, index, written => UnaryFieldArithmetic.accessRuntime fields source.val index written+
      runtime next fields (index+UnaryFieldArithmetic.lookup fields source.val) written
  | .offset value next, fields, index, written => UnaryFieldArithmetic.offsetRuntime fields value index written+
      runtime next fields (index+value) written
  | .save next, fields, index, written => UnaryFieldArithmetic.saveRuntime fields index written+
      runtime next (fields ++ [index]) 0 written

theorem run (p : Program n) (fields : List Nat) (index : Nat) (word : BitString) (spare : Nat)
    (left right : List Symbol) (hlen : fields.length = n) :
    ∃ k, k ≤ runtime p fields index word.length ∧
      steps (machine p) ⟨.running (machine p).start,tape fields index word (space p fields index+spare+1) left right⟩ k =
        ⟨.halted .accept,tape (eval p fields index).1 (eval p fields index).2 word (spare+1) left right⟩ := by
  induction p generalizing fields index with
  | done => exact ⟨1,Nat.le_refl _,by simp only [space, eval, Nat.zero_add]; rfl⟩
  | add source next ih =>
      obtain ⟨a, ha, ht⟩ := ih fields (index+UnaryFieldArithmetic.lookup fields source.val) hlen
      obtain ⟨b, hb, hu⟩ := UnaryFieldArithmetic.access_run fields source index word
        (space next fields (index+UnaryFieldArithmetic.lookup fields source.val)+spare) left right hlen
      obtain ⟨k, hk, hr⟩ := seq_bounded_runs (UnaryFieldArithmetic.access _ source) (machine next) _ _ _ b a .accept hu ht
      exact ⟨k, by simp only [runtime]; omega, by simpa only [space, eval, Nat.add_assoc] using hr⟩
  | offset value next ih =>
      obtain ⟨a, ha, ht⟩ := ih fields (index+value) hlen
      obtain ⟨b, hb, hu⟩ := UnaryFieldArithmetic.offset_run fields value index word
        (space next fields (index+value)+spare) left right
      rw [hlen] at hu
      obtain ⟨k, hk, hr⟩ := seq_bounded_runs (UnaryFieldArithmetic.offset _ value) (machine next) _ _ _ b a .accept hu ht
      exact ⟨k, by simp only [runtime]; omega, by simpa only [space, eval, Nat.add_assoc] using hr⟩
  | save next ih =>
      obtain ⟨a, ha, ht⟩ := ih (fields ++ [index]) 0 (by simp [hlen])
      obtain ⟨b, hb, hu⟩ := UnaryFieldArithmetic.save_run fields index word
        (space next (fields ++ [index]) 0+spare) left right
      rw [hlen] at hu
      obtain ⟨k, hk, hr⟩ := seq_bounded_runs (UnaryFieldArithmetic.save _) (machine next) _ _ _ b a .accept hu ht
      have he : space next (fields ++ [index]) 0+spare+2 = space (.save next) fields index+spare+1 := by
        simp only [space]; omega
      exact ⟨k, by simp only [runtime]; omega, by simpa only [he] using hr⟩

def polynomial : Program n → Polynomial
  | .done => [1]
  | .add _ next => Polynomial.add UnaryFieldArithmetic.polynomial
      (Polynomial.compose (polynomial next) [0,2])
  | .offset value next => Polynomial.add (UnaryFieldArithmetic.offsetPolynomial value)
      (Polynomial.compose (polynomial next) [value,1])
  | .save next => Polynomial.add UnaryFieldArithmetic.savePolynomial
      (Polynomial.compose (polynomial next) [1,1])

theorem eval_measure (p : Program n) (fields : List Nat) (index : Nat) :
    (eval p fields index).1.sum+(eval p fields index).1.length+(eval p fields index).2 =
      fields.sum+fields.length+index+space p fields index := by
  induction p generalizing fields index with
  | done => simp [eval, space]
  | add source next ih =>
      simpa only [eval, space, Nat.add_assoc] using ih fields (index+UnaryFieldArithmetic.lookup fields source.val)
  | offset value next ih =>
      simpa only [eval, space, Nat.add_assoc] using ih fields (index+value)
  | save next ih =>
      have hh := ih (fields ++ [index]) 0
      simp only [eval, space, List.sum_append_nat, List.sum_cons, List.sum_nil,
        List.length_append, List.length_cons, List.length_nil, Nat.add_zero] at *
      omega

def spacePolynomial : Program n → Polynomial
  | .done => [0]
  | .add _ next => Polynomial.add [0,1] (Polynomial.compose (spacePolynomial next) [0,2])
  | .offset value next => Polynomial.add [value] (Polynomial.compose (spacePolynomial next) [value,1])
  | .save next => Polynomial.add [1] (Polynomial.compose (spacePolynomial next) [1,1])

theorem bounds (p : Program n) (fields : List Nat) (index written limit : Nat)
    (hlen : fields.length = n) (h : fields.sum+fields.length+index+written ≤ limit) :
    runtime p fields index written ≤ (polynomial p).eval limit ∧
      space p fields index ≤ (spacePolynomial p).eval limit := by
  induction p generalizing fields index limit with
  | done => simp [runtime, space, polynomial, spacePolynomial, Polynomial.eval]
  | add source next ih =>
      have hs := UnaryFieldArithmetic.lookup_le_sum fields source.val
      have hi : source.val < fields.length := by omega
      have ht := UnaryFieldArithmetic.accessRuntime_le fields source.val index written limit hi h
      obtain ⟨hr, hw⟩ := ih fields (index+UnaryFieldArithmetic.lookup fields source.val) (2*limit) hlen (by omega)
      simpa only [runtime, space, polynomial, spacePolynomial, Polynomial.eval_add,
        Polynomial.eval_compose, Polynomial.eval, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
        Nat.mul_one, Nat.mul_comm limit 2] using
        And.intro (Nat.add_le_add ht hr) (Nat.add_le_add (show UnaryFieldArithmetic.lookup fields source.val ≤ limit by omega) hw)
  | offset value next ih =>
      have ht := UnaryFieldArithmetic.offsetRuntime_le fields value index written limit h
      obtain ⟨hr, hw⟩ := ih fields (index+value) (value+limit) hlen (by omega)
      simpa only [runtime, space, polynomial, spacePolynomial, Polynomial.eval_add,
        Polynomial.eval_compose, Polynomial.eval, Nat.mul_zero, Nat.add_zero, Nat.mul_one] using
        And.intro (Nat.add_le_add ht hr) (Nat.add_le_add_left hw value)
  | save next ih =>
      have ht := UnaryFieldArithmetic.saveRuntime_le fields index written limit h
      have hn : (fields ++ [index]).sum+(fields ++ [index]).length+0+written ≤ 1+limit := by
        simp only [List.sum_append_nat, List.sum_cons, List.sum_nil, List.length_append,
          List.length_cons, List.length_nil]
        omega
      obtain ⟨hr, hw⟩ := ih (fields ++ [index]) 0 (1+limit) (by simp [hlen]) hn
      simpa only [runtime, space, polynomial, spacePolynomial, Polynomial.eval_add,
        Polynomial.eval_compose, Polynomial.eval, Nat.mul_zero, Nat.add_zero, Nat.mul_one] using
        And.intro (Nat.add_le_add ht hr) (Nat.add_le_add_left hw 1)

theorem run_blank_tail (p : Program n) (fields : List Nat) (index : Nat) (word : BitString)
    (left : List Symbol) (hlen : fields.length = n) :
    ∃ k, k ≤ runtime p fields index word.length ∧ ∃ actual,
      steps (machine p) ⟨.running (machine p).start,tape fields index word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (tape (eval p fields index).1 (eval p fields index).2 word 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run p fields index word 0 left [] hlen
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv (machine p)
    (tape_blank_tail fields index word (space p fields index+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (tape_blank_tail _ _ _ _ left)⟩

end PNP.TM.UnaryRegisterProgram
