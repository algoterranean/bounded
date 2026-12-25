import PNP.TM.MarkedReturn

/-! A compositional delimiter invariant for the exact retained counter frames.
It tolerates two adjacent marks across joins, empty counters, and empty gaps. -/

namespace PNP.TM.FrameRoutes

open TripleMark

/-- A segment preserves the boundary condition "at most one trailing mark". -/
def Pass (word : List Symbol) : Prop :=
  ∀ q : Fin 3, q.val ≤ 1 → ∃ r : Fin 3, r.val ≤ 1 ∧ Route q word r

/-- The same boundary condition is available in both travel directions. -/
def Safe (word : List Symbol) : Prop := Pass word ∧ Pass word.reverse

theorem pass_nil : Pass [] := fun q h => ⟨q, h, .nil q⟩

theorem Pass.append (h : Pass word) (g : Pass tail) : Pass (word ++ tail) := by
  intro q hq
  obtain ⟨r, hr, ht⟩ := h q hq
  obtain ⟨u, hu, hv⟩ := g r hr
  exact ⟨u, hu, ht.append hv⟩

theorem safe_nil : Safe [] := ⟨pass_nil, pass_nil⟩

theorem Safe.append (h : Safe word) (g : Safe tail) : Safe (word ++ tail) :=
  ⟨h.1.append g.1, by simpa only [List.reverse_append] using g.2.append h.2⟩

theorem replicate_pass (s : Symbol) (hs : s ≠ .mark) (count : Nat) :
    Pass (List.replicate count s) := by
  intro q hq
  cases count with
  | zero => exact ⟨q, hq, .nil q⟩
  | succ count => exact ⟨0, by decide, Route.replicate_pos s hs count q⟩

theorem nonmarks_reset (word : List Symbol) (h : ∀ s ∈ word, s ≠ .mark)
    (s : Symbol) (hs : s ≠ .mark) (q : Fin 3) : Route q (word ++ [s]) 0 := by
  induction word generalizing q with
  | nil => exact .clean s hs (.nil 0)
  | cons t word ih =>
      exact .clean t (h t (List.mem_cons_self ..))
        (ih (fun u hu => h u (List.mem_cons_of_mem t hu)) 0)

/-- Expanded in left-zipper order, nearest to the active bound first. -/
def frame (bound gap count : Nat) : List Symbol :=
  List.replicate count .zero ++ .mark :: (List.replicate count .one ++ .zero ::
    (List.replicate gap .blank ++ List.replicate bound .one ++ [.mark]))

theorem frame_length (bound gap count : Nat) :
    (frame bound gap count).length = bound + gap + 2 * count + 3 := by
  simp [frame]; omega

private theorem counter_route (count : Nat) (q : Fin 3) (hq : q.val ≤ 1) :
    Route q (List.replicate count .zero ++ .mark :: (List.replicate count .one ++ [.zero])) 0 := by
  cases count with
  | zero =>
      have hc : q = 0 ∨ q = 1 := by omega
      rcases hc with rfl | rfl
      · exact .mark0 (.clean .zero (by decide) (.nil 0))
      · exact .mark1 (.clean .zero (by decide) (.nil 0))
  | succ count =>
      have h₁ := Route.replicate_pos .zero (by decide) count q
      have h₂ := Route.mark0 (Route.replicate_pos .one (by decide) count 1)
      have h₃ := Route.clean .zero (by decide) (q := (0 : Fin 3)) (.nil 0)
      simpa only [List.append_assoc, List.cons_append] using (h₁.append h₂).append h₃

theorem frame_pass (bound gap count : Nat) : Pass (frame bound gap count) := by
  intro q hq
  have hc := counter_route count q hq
  have hg := Route.replicate .blank (by decide) gap
  have hb := Route.replicate .one (by decide) bound
  have hm := Route.mark0 (.nil 1)
  refine ⟨1, by decide, ?_⟩
  simpa only [frame, List.append_assoc, List.cons_append, List.nil_append] using
    ((hc.append hg).append hb).append hm

theorem frame_reverse_pass (bound gap count : Nat) : Pass (frame bound gap count).reverse := by
  intro q hq
  have hr (r : Fin 3) := nonmarks_reset
    (List.replicate bound .one ++ List.replicate gap .blank) (by
      intro s hs
      rcases List.mem_append.mp hs with hs | hs <;>
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs <;> decide) .zero (by decide) r
  have hc : q = 0 ∨ q = 1 := by omega
  have hstart : Route q (.mark :: (List.replicate bound .one ++ List.replicate gap .blank ++ [.zero])) 0 := by
    rcases hc with rfl | rfl
    · exact .mark0 (hr 1)
    · exact .mark1 (hr 2)
  have hones := Route.replicate .one (by decide) count
  have hm := Route.mark0 (.nil 1)
  obtain ⟨r, hle, hzeros⟩ := replicate_pass .zero (by decide) count 1 (by decide)
  refine ⟨r, hle, ?_⟩
  simpa [frame, List.reverse_append, List.reverse_cons, List.append_assoc] using
    ((hstart.append hones).append hm).append hzeros

theorem frame_safe (bound gap count : Nat) : Safe (frame bound gap count) :=
  ⟨frame_pass bound gap count, frame_reverse_pass bound gap count⟩

/-- Guarded route from the first active bound cell to the outer delimiter. -/
theorem outward (h : Safe word) : Route 0 (.one :: .mark :: (word ++ [.one])) 0 := by
  obtain ⟨q, _, hr⟩ := h.1 1 (by decide)
  exact .clean .one (by decide) (.mark0 (hr.append (.clean .one (by decide) (.nil 0))))

/-- The outer guard resets the return scan before it meets retained frames. -/
theorem inward (h : Safe word) : Route 0 (.one :: .mark :: (word ++ [.one])).reverse 0 := by
  obtain ⟨q, hq, hr⟩ := h.2 0 (by decide)
  have hc : q = 0 ∨ q = 1 := by omega
  have he : Route q [.mark, .one] 0 := by
    rcases hc with rfl | rfl
    · exact .mark0 (.clean .one (by decide) (.nil 0))
    · exact .mark1 (.clean .one (by decide) (.nil 0))
  simpa [List.reverse_cons, List.reverse_append, List.append_assoc] using
    Route.clean .one (by decide) (q := (0 : Fin 3)) (hr.append he)

theorem round_trip (h : Safe word) (outer tail : List Symbol) :
    ∃ k, k ≤ 2 * word.length + 26 ∧
      steps MarkedReturn.machine ⟨.running MarkedReturn.machine.start,
        MarkedReturn.inputTape (.mark :: (word ++ [.one])) outer tail⟩ k =
        ⟨.halted .accept, MarkedReturn.inputTape (.mark :: (word ++ [.one])) outer tail⟩ := by
  obtain ⟨k, hk, ht⟩ := MarkedReturn.round_trip (.mark :: (word ++ [.one])) outer tail
    (outward h) (inward h)
  simp only [List.length_cons, List.length_append, List.length_nil] at hk
  exact ⟨k, by omega, ht⟩

end PNP.TM.FrameRoutes
