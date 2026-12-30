import DataKernels

namespace ATG.PaperII.BatchRegion2460
open BatchModel

def rowOnly (r : Row) : Bool := !r.bit || val r.raw r.witness

theorem rosterOf_legal (a F : Raw) (h : F ∈ rosterOf a) :
    (RawParser.parse F).isSome = true :=
  (List.mem_filter.mp h).2

/-- Given exact roster equality, checking each raw parse again is
redundant. This trims the physical checker, not its specification. -/
theorem rowCheck_roster (a : Raw) (p : Pack) :
    rowCheck (rosterOf a) p =
      ((p.rows.map Row.raw == rosterOf a) && p.rows.all rowOnly) := by
  unfold rowCheck rowOnly
  cases h : (p.rows.map Row.raw == rosterOf a) with
  | false => rfl
  | true =>
    have he : p.rows.map Row.raw = rosterOf a := beq_iff_eq.mp h
    have hl : p.rows.all (fun r => (RawParser.parse r.raw).isSome) = true := by
      apply List.all_eq_true.mpr
      intro row hr
      exact rosterOf_legal a row.raw (he ▸ List.mem_map_of_mem hr)
    rw [hl]
    rfl

theorem residual_empty_guard (p : Pack) :
    (negativeRaws p).isEmpty = true ↔ ∀ r ∈ p.rows, r.bit = true := by
  unfold negativeRaws
  simp only [List.isEmpty_iff,List.map_eq_nil_iff,List.filter_eq_nil_iff]
  simp

#print axioms rosterOf_legal
#print axioms rowCheck_roster
#print axioms residual_empty_guard
end ATG.PaperII.BatchRegion2460
