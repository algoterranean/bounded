import PNP.TM.FramedFor
import PNP.TM.RemoteUnaryAppend

/-!
# The physical source loop with an arbitrary marked suffix

The transition table is the existing five-state counted controller around M.
The `data` sequence below describes its successive tapes; it is not consulted
by the machine. Every body invocation must actually transform that suffix
while preserving an arbitrary left frame and restoring its marked anchor.
This permits mixed binary source data between the count and working registers.
-/

namespace PNP.TM.FramedSourceLoop

open SegmentScan FramedOutput FramedFor RemoteUnaryAppend

def marked (rest left : List Symbol) : Tape := fromRight left (.mark :: rest)
def inputTape (count : Nat) (rest left : List Symbol) : Tape :=
  fromRight left (.mark :: (List.replicate count .one ++ .mark :: rest))
def cursorTape (used count : Nat) (rest left : List Symbol) : Tape :=
  fromRight (innerFrame used left) (List.replicate count .one ++ .mark :: rest)

theorem inward_run (count : Nat) (rest left : List Symbol) :
    steps inward ⟨.running inward.start, inputTape count rest left⟩ (count + 2) =
      ⟨.halted .accept, marked rest (innerFrame count left)⟩ := by
  have hs := step_right inward 0 .mark .mark (.running 1) left (List.replicate count .one ++ .mark :: rest) rfl
  have hw := scan_right inward 1 id (List.replicate count .one) (.mark :: left) (.mark :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hw
  have hh : steps inward ⟨.running 1, marked rest (innerFrame count left)⟩ 1 =
      ⟨.halted .accept, marked rest (innerFrame count left)⟩ := rfl
  have ht := chain (chain (j := 1) hs hw) hh
  have he : 1 + count + 1 = count + 2 := by omega
  rwa [he] at ht

theorem outward_run (count : Nat) (rest left : List Symbol) :
    steps outward ⟨.running outward.start, marked rest (innerFrame count left)⟩ (count + 2) =
      ⟨.halted .accept, inputTape count rest left⟩ := by
  have hs := step_left outward 0 .mark .mark (.running 1) (innerFrame count left) rest rfl
  have hw := scan_left outward 1 id (List.replicate count .one) (.mark :: left) (.mark :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hw
  have hh : steps outward ⟨.running 1, fromLeft (.mark :: left) (List.replicate count .one ++ .mark :: rest)⟩ 1 =
      ⟨.halted .accept, inputTape count rest left⟩ := rfl
  have ht := chain (chain (j := 1) hs hw) hh
  have he : 1 + count + 1 = count + 2 := by omega
  rwa [he] at ht

theorem enter (M : TM n) (used remaining : Nat) (rest left : List Symbol) :
    steps (controller M) ⟨.running (control 0), cursorTape used (remaining + 1) rest left⟩ (remaining + 2) =
      ⟨.running (embed M.start), marked rest (holeFrame used remaining left)⟩ := by
  have hs := step_right (controller M) (control 0) .one .blank (.running (control 1))
    (innerFrame used left) (List.replicate remaining .one ++ .mark :: rest) (by rw [controller_control_transition])
  have hw := scan_right (controller M) (control 1) id (List.replicate remaining .one)
    (.blank :: innerFrame used left) (.mark :: rest) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rw [controller_control_transition]; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hw
  have hh : steps (controller M) ⟨.running (control 1), marked rest (holeFrame used remaining left)⟩ 1 =
      ⟨.running (embed M.start), marked rest (holeFrame used remaining left)⟩ := by
    simp [steps, step, marked, fromRight, Tape.read, controller_control_transition, Tape.write, applyMove]
  have ht := chain (chain (j := 1) hs hw) hh
  have he : 1 + remaining + 1 = remaining + 2 := by omega
  rw [he] at ht
  simpa [cursorTape, List.replicate_succ] using ht

theorem restore (M : TM n) (used remaining : Nat) (rest left : List Symbol) :
    steps (controller M) ⟨.running (control 2), marked rest (holeFrame used remaining left)⟩ (remaining + 2) =
      ⟨.running (control 0), cursorTape (used + 1) remaining rest left⟩ := by
  have hs := step_left (controller M) (control 2) .mark .mark (.running (control 3))
    (holeFrame used remaining left) rest (by rw [controller_control_transition])
  have hw := scan_left (controller M) (control 3) id (List.replicate remaining .one)
    (.blank :: innerFrame used left) (.mark :: rest) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rw [controller_control_transition]; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hw
  have hh := step_right (controller M) (control 3) .blank .one (.running (control 0))
    (innerFrame used left) (List.replicate remaining .one ++ .mark :: rest) (by rw [controller_control_transition])
  have ht := chain (chain (j := 1) hs hw) (k := 1) hh
  have he : 1 + remaining + 1 = remaining + 2 := by omega
  rw [he] at ht
  simpa [cursorTape, innerFrame, List.replicate_succ] using ht

theorem loop_run (M : TM n) (data : Nat → List Symbol) (used count budget : Nat) (left : List Symbol)
    (hbody : ∀ i, i < count → ∀ frame,
      ∃ k, k + 2 * count + 4 ≤ budget ∧
        steps M ⟨.running M.start, marked (data i) frame⟩ k = ⟨.halted .accept, marked (data (i + 1)) frame⟩) :
    ∃ k, k ≤ count * budget + 1 ∧
      steps (controller M) ⟨.running (control 0), cursorTape used count (data 0) left⟩ k =
        ⟨.halted .accept, marked (data count) (innerFrame (used + count) left)⟩ := by
  induction count generalizing used data with
  | zero =>
      refine ⟨1, by simp, ?_⟩
      simp [steps, step, cursorTape, marked, controller_control_transition, fromRight, Tape.read, Tape.write, applyMove]
  | succ count ih =>
      obtain ⟨a, ha, ht⟩ := hbody 0 (by omega) (holeFrame used count left)
      obtain ⟨b, hb, hu⟩ := Subroutine.bounded_run M (controller M) embed resume
        (controller_embedded_transition M) _ _ _ .accept ht
      have hfirst := chain (chain (enter M used count (data 0) left) hu) (restore M used count (data 1) left)
      obtain ⟨c, hc, hv⟩ := ih (fun i => data (i + 1)) (used + 1) (by
        intro i hi frame
        obtain ⟨k, hk, hr⟩ := hbody (i + 1) (by omega) frame
        exact ⟨k, by omega, hr⟩)
      refine ⟨count + 2 + b + (count + 2) + c, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · have hr := chain hfirst hv
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr

theorem run (M : TM n) (data : Nat → List Symbol) (count bodyBudget : Nat) (left : List Symbol)
    (hbody : ∀ i, i < count → ∀ frame,
      ∃ k, k ≤ bodyBudget ∧
        steps M ⟨.running M.start, marked (data i) frame⟩ k = ⟨.halted .accept, marked (data (i + 1)) frame⟩) :
    ∃ k, k ≤ count * (bodyBudget + 2 * count + 4) + 2 ∧
      steps (controller M) ⟨.running (controller M).start, inputTape count (data 0) left⟩ k =
        ⟨.halted .accept, marked (data count) (innerFrame count left)⟩ := by
  have hs : steps (controller M) ⟨.running (controller M).start, inputTape count (data 0) left⟩ 1 =
      ⟨.running (control 0), cursorTape 0 count (data 0) left⟩ := by
    exact step_right (controller M) (control 4) .mark .mark (.running (control 0)) left
      (List.replicate count .one ++ .mark :: data 0) (by rw [controller_control_transition])
  obtain ⟨k, hk, ht⟩ := loop_run M data 0 count (bodyBudget + 2 * count + 4) left (by
    intro i hi frame
    obtain ⟨j, hj, hr⟩ := hbody i hi frame
    exact ⟨j, by omega, hr⟩)
  refine ⟨1 + k, by omega, ?_⟩
  simpa only [Nat.zero_add] using chain hs ht

end PNP.TM.FramedSourceLoop
