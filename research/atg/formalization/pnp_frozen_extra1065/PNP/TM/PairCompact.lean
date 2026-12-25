import PNP.TM.SegmentScan
import PNP.TM.BoundedComposition
import PNP.Complexity.ForwardNP.Foundations

/-! Decode doubled input bits while preserving the separate certificate.
The decoded prefix is compacted in place; erased cells form one blank gap
before the certificate's new left mark. Closing and moving that certificate
block across the gap is a separate controller. -/

namespace PNP.TM.PairCompact

open PNP.Strings PNP.Complexity SegmentScan

def check (b : Bool) : Fin 8 := if b then 2 else 1
def back (b : Bool) : Fin 8 := if b then 4 else 3
def emit (b : Bool) : Fin 8 := if b then 6 else 5

def machine : TM 8 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero => ⟨.running 1, .blank, .right⟩
    | 0, .one => ⟨.running 2, .blank, .right⟩
    | 1, .zero => ⟨.running 3, .mark, .left⟩
    | 1, .one => ⟨.halted .accept, .mark, .stay⟩
    | 2, .one => ⟨.running 4, .mark, .left⟩
    | 3, .blank => ⟨.running 3, .blank, .left⟩
    | 4, .blank => ⟨.running 4, .blank, .left⟩
    | 3, s => ⟨.running 5, s, .right⟩
    | 4, s => ⟨.running 6, s, .right⟩
    | 5, .blank => ⟨.running 7, .zero, .right⟩
    | 6, .blank => ⟨.running 7, .one, .right⟩
    | 7, .blank => ⟨.running 7, .blank, .right⟩
    | 7, .mark => ⟨.running 0, .blank, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem pair_run (b : Bool) (gap : Nat) (edge : Symbol) (older rest : List Symbol) (he : edge ≠ .blank) :
    steps machine ⟨.running 0, fromRight (List.replicate gap .blank ++ edge :: older)
      (bitToSymbol b :: bitToSymbol b :: rest)⟩ (2 * gap + 6) =
        ⟨.running 0, fromRight (List.replicate (gap + 1) .blank ++ bitToSymbol b :: edge :: older) rest⟩ := by
  have h0 : steps machine ⟨.running 0, fromRight (List.replicate gap .blank ++ edge :: older)
      (bitToSymbol b :: bitToSymbol b :: rest)⟩ 2 =
      ⟨.running (back b), fromLeft (List.replicate (gap + 1) .blank ++ edge :: older) (.mark :: rest)⟩ := by
    cases b <;> rfl
  have h1 := scan_left machine (back b) id (List.replicate (gap + 1) .blank) (edge :: older) (.mark :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h1
  have h2 := step_right machine (back b) edge edge (.running (emit b)) older
    (List.replicate (gap + 1) .blank ++ .mark :: rest) (by cases b <;> cases edge <;> simp_all [machine, back, emit])
  have h3 := step_right machine (emit b) .blank (bitToSymbol b) (.running 7) (edge :: older)
    (List.replicate gap .blank ++ .mark :: rest) (by cases b <;> rfl)
  have h4 := scan_right machine 7 id (List.replicate gap .blank) (bitToSymbol b :: edge :: older) (.mark :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h4
  have h5 := step_right machine 7 .mark .blank (.running 0)
    (List.replicate gap .blank ++ bitToSymbol b :: edge :: older) rest rfl
  have ht := chain (chain (chain (chain (chain h0 h1) (j := 1) h2) (j := 1) h3) h4) (j := 1) h5
  simpa only [show 2 + (gap + 1) + 1 + 1 + gap + 1 = 2 * gap + 6 by omega,
    List.replicate_succ, List.cons_append] using ht

/-- `rest` is arbitrary certificate data and is never inspected. -/
theorem run (word : BitString) (gap : Nat) (edge : Symbol) (older rest : List Symbol) (he : edge ≠ .blank) :
    steps machine ⟨.running machine.start, fromRight (List.replicate gap .blank ++ edge :: older)
      ((dbl word).map bitToSymbol ++ .zero :: .one :: rest)⟩
      (word.length * (2 * gap + word.length + 5) + 2) =
        ⟨.halted .accept, fromRight
          (List.replicate (gap + word.length + 1) .blank ++ (word.map bitToSymbol).reverse ++ edge :: older) (.mark :: rest)⟩ := by
  induction word generalizing gap edge older with
  | nil =>
    simp only [dbl, List.map_nil, List.nil_append, List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero,
      List.reverse_nil, List.replicate_succ, List.cons_append, List.append_nil]
    rfl
  | cons b word ih =>
    have h0 := pair_run b gap edge older ((dbl word).map bitToSymbol ++ .zero :: .one :: rest) he
    have h1 := ih (gap + 1) (bitToSymbol b) (edge :: older) (by cases b <;> decide)
    have ht := chain h0 h1
    have htime : 2 * gap + 6 + (word.length * (2 * (gap + 1) + word.length + 5) + 2) =
        (b :: word).length * (2 * gap + (b :: word).length + 5) + 2 := by
      simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    rw [htime] at ht
    simpa only [dbl, List.map_cons, List.cons_append, List.length_cons, List.reverse_cons, List.singleton_append,
      List.append_assoc, show gap + 1 + word.length + 1 = gap + (word.length + 1) + 1 by omega] using ht

def anchor : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, _ => ⟨.running 1, s, .left⟩
    | 1, .blank => ⟨.halted .accept, .mark, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem anchor_run (input : BitString) :
    steps anchor (initConfig anchor input) 2 =
      ⟨.halted .accept, fromRight [.mark] (input.map bitToSymbol)⟩ := by cases input <;> rfl

def rawMachine : TM 10 := seq anchor machine

def outputTape (input cert : BitString) : Tape :=
  fromRight (List.replicate (input.length + 1) .blank ++ (input.map bitToSymbol).reverse ++ [.mark])
    (.mark :: cert.map bitToSymbol)

theorem raw_run (input cert : BitString) :
    ∃ k, k ≤ input.length * (input.length + 5) + 4 ∧
      steps rawMachine (initConfig rawMachine (encodeSD input cert)) k =
        ⟨.halted .accept, outputTape input cert⟩ := by
  have ht := run input 0 .mark [] (cert.map bitToSymbol) (by decide)
  have ht' : steps machine ⟨.running machine.start, fromRight [.mark] ((encodeSD input cert).map bitToSymbol)⟩
      (input.length * (input.length + 5) + 2) = ⟨.halted .accept, outputTape input cert⟩ := by
    simpa [encodeSD, outputTape] using ht
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs anchor machine _ _ _ 2 (input.length * (input.length + 5) + 2) .accept
    (anchor_run (encodeSD input cert)) ht'
  exact ⟨k, by omega, hu⟩

/-- Invalid doubled pairs or a missing terminator reject in bounded time. -/
theorem reject_run (raw : BitString) (gap : Nat) (edge : Symbol) (older : List Symbol)
    (he : edge ≠ .blank) (hp : parseSD raw = none) :
    ∃ k tape, k ≤ raw.length * (2 * gap + raw.length + 5) + 2 ∧
      steps machine ⟨.running machine.start,
        fromRight (List.replicate gap .blank ++ edge :: older) (raw.map bitToSymbol)⟩ k = ⟨.halted .reject, tape⟩ := by
  cases raw with
  | nil => exact ⟨1, _, by simp, rfl⟩
  | cons b raw =>
    cases raw with
    | nil => exact ⟨2, _, by simp, by cases b <;> rfl⟩
    | cons c raw =>
      by_cases hbc : b = c
      · subst c
        have hr : parseSD raw = none := by cases b <;> cases ht : parseSD raw <;> simp_all [parseSD]
        obtain ⟨k, tape, hk, ht⟩ := reject_run raw (gap + 1) (bitToSymbol b) (edge :: older)
          (by cases b <;> decide) hr
        have h0 := pair_run b gap edge older (raw.map bitToSymbol) he
        refine ⟨2 * gap + 6 + k, tape, ?_, chain h0 ht⟩
        simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at hk ⊢
        omega
      · cases b <;> cases c
        · contradiction
        · simp [parseSD] at hp
        · exact ⟨2, _, by simp, rfl⟩
        · contradiction
termination_by raw.length

theorem raw_reject (raw : BitString) (hp : parseSD raw = none) :
    ∃ k tape, k ≤ raw.length * (raw.length + 5) + 4 ∧
      steps rawMachine (initConfig rawMachine raw) k = ⟨.halted .reject, tape⟩ := by
  obtain ⟨a, tape, ha, h0⟩ := reject_run raw 0 .mark [] (by decide) hp
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs anchor machine _ _ _ 2 a .reject (anchor_run raw) h0
  refine ⟨k, tape, ?_, ht⟩
  simp only [Nat.mul_zero, Nat.zero_add] at ha
  omega

theorem parse_reconstruct (raw input cert : BitString) (hp : parseSD raw = some (input, cert)) :
    encodeSD input cert = raw := by
  cases raw with
  | nil => simp [parseSD] at hp
  | cons b raw =>
    cases raw with
    | nil => cases b <;> simp [parseSD] at hp
    | cons c raw =>
      by_cases hbc : b = c
      · subst c
        have hm : (parseSD raw).map (fun p => (b :: p.1, p.2)) = some (input, cert) := by
          cases b <;> exact hp
        obtain ⟨⟨word, certificate⟩, hr, he⟩ := Option.map_eq_some_iff.mp hm
        cases he
        have ht := parse_reconstruct raw word certificate hr
        simpa only [encodeSD, dbl, List.cons_append] using congrArg (fun tail => b :: b :: tail) ht
      · cases b <;> cases c
        · contradiction
        · simp only [parseSD, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          rfl
        · simp [parseSD] at hp
        · contradiction
termination_by raw.length

end PNP.TM.PairCompact
