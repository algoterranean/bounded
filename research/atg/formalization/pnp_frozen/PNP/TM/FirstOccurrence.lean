import PNP.TM.FirstOccurrenceLoop
import PNP.TM.LiteralWorkspaceReset
import PNP.TM.WithCleanup

/-! A complete first-occurrence operation on the prepared parser tape.
The machine accepts exactly j<=seen and increments seen exactly at j=seen.
Both outcomes restore the request counter, the assignment length, all data,
and the head. Failure does not change seen. -/
namespace PNP.TM.FirstOccurrence

open PNP.Strings FirstOccurrenceLoop

def cleanup : TM 23 := seq LiteralWorkspaceReset.requests (SeenCounter.machine .restore)

def cleanupTime (length index seen width size : Nat) : Nat :=
  (index + 1) * (2 * (length + index) + 7) + 2 * (width + size + seen) + 7

theorem cleanup_run (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (length ju jr su sr : Nat) (older : List Symbol) :
    ∃ t, t ≤ cleanupTime length (ju + jr) (su + sr) assignment.length formula.length ∧
      steps cleanup ⟨.running cleanup.start, layout assignment formula length ju jr su sr older⟩ t =
        ⟨.halted .accept, layout assignment formula length 0 (ju + jr) 0 (su + sr) older⟩ := by
  obtain ⟨i, hi, hr⟩ := LiteralWorkspaceReset.requests_run ju jr 0 length older (SeenCounter.data assignment formula su sr)
  have hr' : steps LiteralWorkspaceReset.requests ⟨.running LiteralWorkspaceReset.requests.start,
      layout assignment formula length ju jr su sr older⟩ i =
      ⟨.halted .accept, layout assignment formula length 0 (ju + jr) su sr older⟩ := by
    simpa only [layout_offset] using hr
  have hs := SeenCounter.restore assignment formula hf su sr (left length 0 (ju + jr) older)
  obtain ⟨t, ht, he⟩ := seq_bounded_runs LiteralWorkspaceReset.requests (SeenCounter.machine .restore)
    _ _ _ i (2 * (assignment.length + formula.length + su) + 7) .accept hr' hs
  have hb := Nat.mul_le_mul_right (2 * (length + (ju + jr)) + 7) (show jr + 1 ≤ ju + jr + 1 by omega)
  rw [show length + 0 + ju + jr = length + (ju + jr) by omega] at hi
  exact ⟨t, by unfold cleanupTime; omega, he⟩

def machine : TM 82 := WithCleanup.machine FirstOccurrenceLoop.machine cleanup
def next (index seen : Nat) : Nat := if index = seen then seen + 1 else seen
def time (length index seen width size : Nat) : Nat :=
  (index + 1) * cost length index seen width size + cleanupTime length index (seen + 1) width size

theorem run (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (length index seen : Nat) (older : List Symbol) :
    ∃ t, t ≤ time length index seen assignment.length formula.length ∧
      steps machine ⟨.running machine.start, layout assignment formula length 0 index 0 seen older⟩ t =
        ⟨.halted (if index ≤ seen then .accept else .reject),
          layout assignment formula length 0 index 0 (next index seen) older⟩ := by
  by_cases h : index ≤ seen
  · obtain ⟨i, hi, hr⟩ := success assignment formula hf length 0 index 0 seen older h
    simp only [Nat.zero_add] at hi hr
    obtain ⟨j, hj, hs⟩ := cleanup_run assignment formula hf length 0 index 0
      (seen + if index = seen then 1 else 0) older
    simp only [Nat.zero_add] at hj hs
    obtain ⟨t, ht, he⟩ := WithCleanup.run FirstOccurrenceLoop.machine cleanup _ _ _ i j .accept hr hs
    have hn : seen + (if index = seen then 1 else 0) = next index seen := by
      by_cases he : index = seen <;> simp [next, he]
    have hb : next index seen ≤ seen + 1 := by unfold next; split <;> omega
    rw [hn] at hj he
    exact ⟨t, by unfold time cleanupTime at *; omega, by simpa only [h, ↓reduceIte] using he⟩
  · have hslt : seen < index := by omega
    obtain ⟨i, hi, hr⟩ := failure assignment formula hf length 0 index 0 seen older hslt
    simp only [Nat.zero_add] at hi hr
    obtain ⟨j, hj, hs⟩ := cleanup_run assignment formula hf length (seen + 1) (index - seen - 1) seen 0 older
    have hsum : seen + 1 + (index - seen - 1) = index := by omega
    simp only [hsum, Nat.add_zero] at hj hs
    obtain ⟨t, ht, he⟩ := WithCleanup.run FirstOccurrenceLoop.machine cleanup _ _ _ i j .reject hr hs
    have hb := Nat.mul_le_mul_right (cost length index seen assignment.length formula.length)
      (show seen + 1 ≤ index + 1 by omega)
    refine ⟨t, ?_, ?_⟩
    · unfold time cleanupTime at *; omega
    · simpa only [h, ↓reduceIte, next, show index ≠ seen by omega] using he

theorem time_bound {length index seen width size bound : Nat} (hm : length ≤ bound) (hj : index ≤ bound)
    (hs : seen ≤ bound) (hw : width ≤ bound) (hf : size ≤ bound) :
    time length index seen width size ≤ 64 * (bound + 1) * (bound + 1) := by
  have h1 := Nat.mul_le_mul (show index + 1 ≤ bound + 1 by omega)
    (show cost length index seen width size ≤ 10 * bound + 16 by unfold cost; omega)
  have h2 := Nat.mul_le_mul (show index + 1 ≤ bound + 1 by omega)
    (show 2 * (length + index) + 7 ≤ 4 * bound + 7 by omega)
  unfold time cleanupTime
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc,
    Nat.mul_left_comm bound] at h1 h2 ⊢
  omega

end PNP.TM.FirstOccurrence
