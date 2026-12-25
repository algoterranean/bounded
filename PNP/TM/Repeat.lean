import PNP.TM.BoundedComposition
import PNP.TM.CleanTransducer

/-! Fixed repetition of a subroutine. The repetition count is compiled into
finite control; this construction is for constants, not input-dependent loops.
Every invocation uses the previous invocation's exact output tape. -/

namespace PNP.TM.Repeat

def size (n : Nat) : Nat → Nat
  | 0 => 1
  | count + 1 => n + size n count

def done : TM 1 where
  start := 0
  transition := fun _ s => ⟨.halted .accept, s, .stay⟩

def machine (M : TM n) : (count : Nat) → TM (size n count)
  | 0 => done
  | count + 1 => seq M (machine M count)

/-- A fixed number of calls, including the final one-step accepting state. -/
theorem bounded_runs (M : TM n) (count : Nat) (tape : Nat → Tape) (budget : Nat)
    (hcall : ∀ i, ∃ k, k ≤ budget ∧
      steps M ⟨.running M.start, tape i⟩ k = ⟨.halted .accept, tape (i + 1)⟩)
    (offset : Nat) :
    ∃ k, k ≤ count * budget + 1 ∧
      steps (machine M count) ⟨.running (machine M count).start, tape offset⟩ k =
        ⟨.halted .accept, tape (offset + count)⟩ := by
  induction count generalizing offset with
  | zero =>
      refine ⟨1, by simp, ?_⟩
      simp only [Nat.add_zero]
      cases tape offset
      rfl
  | succ count ih =>
      obtain ⟨i, hi, ht⟩ := hcall offset
      obtain ⟨j, hj, hu⟩ := ih (offset + 1)
      obtain ⟨k, hk, hv⟩ := seq_bounded_runs M (machine M count) _ _ _ i j .accept ht hu
      refine ⟨k, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]
        omega
      · simpa [machine, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv

/-- Fixed repetition with whole-tape equivalence between calls. The interval
restriction avoids requiring a body contract outside the compiled iteration
range. Each call still runs on the actual tape returned by its predecessor. -/
theorem bounded_runs_equiv (M : TM n) (count offset : Nat) (tape : Nat → Tape) (budget : Nat)
    (hcall : ∀ i, offset ≤ i → i < offset+count → ∃ k, k ≤ budget ∧ ∃ actual,
      steps M ⟨.running M.start,tape i⟩ k = ⟨.halted .accept,actual⟩ ∧
        Tape.TapeEquiv actual (tape (i+1))) :
    ∃ k, k ≤ count*budget+1 ∧ ∃ actual,
      steps (machine M count) ⟨.running (machine M count).start,tape offset⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual (tape (offset+count)) := by
  induction count generalizing offset with
  | zero =>
    refine ⟨1,by omega,tape offset,?_,?_⟩
    · cases tape offset; rfl
    · simpa only [Nat.add_zero] using Tape.TapeEquiv.refl (tape offset)
  | succ count ih =>
    obtain ⟨a,ha,middle,ht,heq⟩ := hcall offset (by omega) (by omega)
    obtain ⟨b,hb,last,hu,hl⟩ := ih (offset+1) (fun i hi hj => hcall i (by omega) (by omega))
    obtain ⟨actual,hactual,hphysical⟩ := run_of_tapeEquiv (machine M count) heq hu
    obtain ⟨k,hk,hr⟩ := seq_bounded_runs M (machine M count) _ _ _ a b .accept ht hactual
    refine ⟨k,by rw [Nat.add_mul,Nat.one_mul]; omega,actual,hr,?_⟩
    have he := hphysical.trans hl
    simpa only [Nat.add_assoc,Nat.add_comm 1 count] using he

end PNP.TM.Repeat
