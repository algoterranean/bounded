import PaperIILoader
/- Actual checker equivalence to the graph in
PaperIISaturatedSourceHull.NativeVerdict, PaperIITypedNativeTotal.typedVerdict.
The graph expressions are repeated verbatim except records expanded into
makeChain. This import deliberately uses PaperI's original checker/clock
theorems and does not assume formed CN NativeNames. -/
namespace L1668
open PaperI PaperI.Native ATG.PaperII.Loader

def actualRecords (A : Code) (F : Bits) (t : Nat) : List Config :=
  makeChain (step .decision (some A) F) (initial .decision (some A) t) t

def verdictGraph (A : Code) (d : Nat) (F : Bits) (t : Nat)
    (z w : Bits) (b : Bool) : Prop :=
  (∃ W : Nat → Nat, Term A F d t (actualRecords A F t) W) ∧
  checkPackedTrace .decision (markedCode .decision A) (mark F) t z=true ∧
  checkPackedClock (F.length+2) t d w=true ∧
  ((actualRecords A F t).getD t (initial .decision (some A) t)).state =
    (if b then A.q else A.q+1)

def liveB (A : Code) (F : Bits) (t : Nat) : Bool :=
  (List.range t).all (fun i =>
    decide (((actualRecords A F t).getD i (initial .decision (some A) t)).state < A.q))

def nativeCore (A : Code) (d : Nat) (F : Bits) (t : Nat)
    (z w : Bits) (b : Bool) : Bool :=
  decide (0<d) && decide (0<t) && liveB A F t &&
  checkPackedTrace .decision (markedCode .decision A) (mark F) t z &&
  checkPackedClock (F.length+2) t d w &&
  decide (((actualRecords A F t).getD t (initial .decision (some A) t)).state =
    (if b then A.q else A.q+1))

theorem actual_rows (A : Code) (F : Bits) (t : Nat) :
    RowsSem .decision (some A) F t (actualRecords A F t) :=
  ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩

theorem nativeCore_exact (A : Code) (d : Nat) (F : Bits) (t : Nat)
    (z w : Bits) (b : Bool) : nativeCore A d F t z w b=true ↔ verdictGraph A d F t z w b := by
  simp only [nativeCore, Bool.and_eq_true, decide_eq_true_eq,
    liveB, List.all_eq_true, List.mem_range, verdictGraph]
  constructor
  · rintro ⟨⟨⟨⟨⟨hd,ht⟩,hl⟩,hz⟩,hw⟩,hb⟩
    have hfirst : firstTerminalRows .decision A F t (actualRecords A F t) := by
      refine ⟨actual_rows A F t,ht,hl,?_⟩
      cases b <;> simp_all
    have hc := packedClock_sound (show 1 ≤ F.length+2 by omega) (by omega : 1≤t) hw
    exact ⟨(term_clock_exact A F d t _).mpr ⟨hd,hfirst,hc⟩,hz,hw,hb⟩
  · rintro ⟨⟨W,hW⟩,hz,hw,hb⟩
    obtain ⟨hd,hfirst,_⟩ := (term_clock_exact A F d t _).mp ⟨W,hW⟩
    exact ⟨⟨⟨⟨⟨hd,hfirst.2.1⟩,hfirst.2.2.1⟩,hz⟩,hw⟩,hb⟩

theorem clock_fuels_both {b t d : Nat} {w : Bits}
    (h : checkPackedClock b t d w=true) : t≤w.length ∧ d≤w.length := by
  rw [packedClock_length h]
  constructor
  · have hmul := Nat.mul_le_mul_right (t+1) (show 1≤d+1 by omega)
    simp only [Nat.one_mul] at hmul
    omega
  · have hmul := Nat.mul_le_mul_left (d+1) (show 1≤t+1 by omega)
    simp only [Nat.mul_one] at hmul
    omega

def cappedTerminal (A : Code) (d : Nat) (F : Bits) (t : Nat)
    (z w : Bits) (b : Bool) : Bool :=
  if t≤w.length ∧ d≤w.length then nativeCore A d F t z w b else false

theorem cappedTerminal_exact (A : Code) (d : Nat) (F : Bits) (t : Nat)
    (z w : Bits) (b : Bool) : cappedTerminal A d F t z w b=true ↔ verdictGraph A d F t z w b := by
  unfold cappedTerminal
  split
  · exact nativeCore_exact A d F t z w b
  · rename_i h
    constructor
    · intro hf; contradiction
    · intro hv
      exact False.elim (h (clock_fuels_both hv.2.2.1))

def clippedUnary (n : Nat) (w : Bits) : Bits :=
  if n≤w.length then List.replicate n true else []

theorem materialize_degree {b t d : Nat} {w : Bits}
    (h : checkPackedClock b t d w=true) :
    (clippedUnary d w).length=d ∧ (clippedUnary t w).length=t := by
  obtain ⟨ht,hd⟩ := clock_fuels_both h
  simp [clippedUnary,ht,hd]

def typedGraph (E : Bits) (d : Nat) (F : Bits) (t : Nat)
    (z w : Bits) (b : Bool) : Prop :=
  F ≠ [] ∧ ∃ A,parseMarked .decision E=some A ∧
    verdictGraph A d (F.dropLast) t z w b

def typedChecked (E : Bits) (d : Nat) (F : Bits) (t : Nat)
    (z w : Bits) (b : Bool) : Bool :=
  if F=[] then false else
    match parseMarked .decision E with
    | none => false
    | some A => cappedTerminal A d F.dropLast t z w b

theorem typedChecked_exact (E : Bits) (d : Nat) (F : Bits) (t : Nat)
    (z w : Bits) (b : Bool) : typedChecked E d F t z w b=true ↔ typedGraph E d F t z w b := by
  unfold typedChecked typedGraph
  split
  · rename_i h
    simp [h]
  · rename_i h
    cases he:parseMarked .decision E with
    | none => simp
    | some A => simp [h,cappedTerminal_exact]

#print axioms actual_rows
#print axioms nativeCore_exact
#print axioms clock_fuels_both
#print axioms cappedTerminal_exact
#print axioms materialize_degree
#print axioms typedChecked_exact
end L1668
