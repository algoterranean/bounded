import PNP.PrefixCode
import PNP.TM.SegmentScan
import PNP.TM.CleanTransducer

/-! Check whether the first unary header terminates, then return to a clean
copy of the unchanged raw input. This separates the only parser failure that
occurs before allocation of the zero-guarded workspace delimiter. -/
namespace PNP.TM.HeaderGate

open PNP.Strings PNP.Complexity SegmentScan Tape

def machine : TM 3 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 0, s, .right⟩
    | 0, .zero => ⟨.running 1, s, .left⟩
    | 0, .blank => ⟨.running 2, s, .left⟩
    | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .blank => ⟨.halted .accept, s, .right⟩
    | 2, .one => ⟨.running 2, s, .left⟩
    | 2, .blank => ⟨.halted .reject, s, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {a b c : Config 3} {i j : Nat}
    (h : steps machine a i = b) (g : steps machine b j = c) : steps machine a (i + j) = c := by
  rw [steps_add, h, g]

theorem terminated (count : Nat) (tail : List Symbol) :
    steps machine ⟨.running machine.start, fromRight [] (List.replicate count .one ++ .zero :: tail)⟩
      (2 * count + 2) =
      ⟨.halted .accept, fromRight [.blank] (List.replicate count .one ++ .zero :: tail)⟩ := by
  have h0 := scan_right machine 0 id (List.replicate count .one) [] (.zero :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate, List.append_nil] at h0
  have h1 := step_left machine 0 .zero .zero (.running 1) (List.replicate count .one) tail rfl
  have h2 := scan_left machine 1 id (List.replicate count .one) [] (.zero :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate, List.append_nil] at h2
  have h3 := step_right machine 1 .blank .blank (.halted .accept) []
    (List.replicate count .one ++ .zero :: tail) rfl
  have ht := chain (chain (chain h0 (j := 1) h1) h2) (j := 1) h3
  have he : count + 1 + count + 1 = 2 * count + 2 := by omega
  simpa only [he] using ht

theorem unterminated (count : Nat) :
    steps machine ⟨.running machine.start, fromRight [] (List.replicate count .one)⟩
      (2 * count + 2) =
      ⟨.halted .reject, fromRight [.blank] (List.replicate count .one ++ [.blank])⟩ := by
  have h0 := scan_right machine 0 id (List.replicate count .one) [] [] (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate, List.append_nil] at h0
  have h1 : steps machine ⟨.running 0, fromRight (List.replicate count .one) []⟩ 1 =
      ⟨.running 2, fromLeft (List.replicate count .one) [.blank]⟩ := by cases count <;> rfl
  have h2 := scan_left machine 2 id (List.replicate count .one) [] [.blank] (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate, List.append_nil] at h2
  have h3 := step_right machine 2 .blank .blank (.halted .reject) []
    (List.replicate count .one ++ [.blank]) rfl
  have ht := chain (chain (chain h0 h1) h2) (j := 1) h3
  have he : count + 1 + count + 1 = 2 * count + 2 := by omega
  simpa only [he] using ht

theorem init_eq (raw : BitString) : initTape raw = fromRight [] (raw.map bitToSymbol) := by
  cases raw <;> rfl

theorem returned_equiv (raw : BitString) :
    TapeEquiv (fromRight [.blank] (raw.map bitToSymbol)) (initTape raw) := by
  cases raw <;> exact ⟨rfl, ListEquiv.blank_nil, .refl _⟩

theorem returned_end_equiv (raw : BitString) :
    TapeEquiv (fromRight [.blank] (raw.map bitToSymbol ++ [.blank])) (initTape raw) := by
  cases raw with
  | nil => exact ⟨rfl, ListEquiv.blank_nil, .refl _⟩
  | cons b rest => exact ⟨rfl, ListEquiv.blank_nil, ListEquiv.append_blank _⟩

theorem accept_run (raw rest : BitString) (count : Nat)
    (hp : PrefixCode.parseNat raw = some (count, rest)) :
    ∃ k, k ≤ 2 * raw.length + 2 ∧ ∃ actual,
      steps machine (initConfig machine raw) k = ⟨.halted .accept, actual⟩ ∧
      TapeEquiv actual (initTape raw) := by
  have he : raw.map bitToSymbol = List.replicate count Symbol.one ++ .zero :: rest.map bitToSymbol := by
    rw [← PrefixCode.parseNat_reconstruct raw count rest hp]
    simp [PrefixCode.encodeNat, bitToSymbol]
  have hs := terminated count (rest.map bitToSymbol)
  rw [← he, ← init_eq] at hs
  have hl := congrArg List.length (PrefixCode.parseNat_reconstruct raw count rest hp)
  simp only [List.length_append, PrefixCode.encodeNat_length] at hl
  exact ⟨2 * count + 2, by omega, _, hs, returned_equiv raw⟩

theorem reject_run (raw : BitString) (hp : PrefixCode.parseNat raw = none) :
    ∃ k, k ≤ 2 * raw.length + 2 ∧ ∃ actual,
      steps machine (initConfig machine raw) k = ⟨.halted .reject, actual⟩ ∧
      TapeEquiv actual (initTape raw) := by
  have he : raw.map bitToSymbol = List.replicate raw.length Symbol.one := by
    have ht := congrArg (List.map bitToSymbol) ((PrefixCode.parseNat_none_iff raw).mp hp)
    simpa only [List.map_replicate, bitToSymbol] using ht
  have hs := unterminated raw.length
  rw [← he, ← init_eq] at hs
  exact ⟨2 * raw.length + 2, Nat.le_refl _, _, hs, returned_end_equiv raw⟩

/-- Once the entire input is blank, its former head position is immaterial
to the fresh-tape contract. No return counter is needed to clear raw input. -/
def clearInput : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .zero | .one => ⟨.running 0, .blank, .right⟩
    | .blank => ⟨.halted .accept, s, .stay⟩
    | .mark => ⟨.halted .reject, s, .stay⟩

theorem clear_run (raw : BitString) :
    ∃ actual, steps clearInput (initConfig clearInput raw) (raw.length + 1) = ⟨.halted .accept, actual⟩ ∧
      TapeEquiv actual (initTape []) := by
  have hs := scan_right clearInput 0 (fun _ => .blank) (raw.map bitToSymbol) [] [] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_const', List.length_map, List.reverse_replicate, List.append_nil] at hs
  rw [← init_eq] at hs
  refine ⟨fromRight (List.replicate raw.length .blank) [], ?_, rfl, ?_, .refl []⟩
  · change steps clearInput ⟨.running 0, initTape raw⟩ (raw.length + 1) = _
    rw [steps_add, hs]; rfl
  · have hblank (count : Nat) : ListEquiv (List.replicate count .blank) [] := by
      induction count with
      | zero => exact .refl []
      | succ count ih => intro i; cases i with
        | zero => rfl
        | succ i => exact ih i
    exact hblank raw.length

end PNP.TM.HeaderGate
