import Init
namespace Z1437

def Pass (yes valid supplied : Bool) : Prop := if yes then supplied = true else valid = false

theorem truthful_small (sat valid : Bool) (h : valid = true → sat = true) :
    Pass sat valid sat := by cases sat <;> cases valid <;> simp_all [Pass]

theorem forced_large (valid : Bool) : Pass valid valid valid := by cases valid <;> simp [Pass]

theorem two_round_small_or_forced (sat valid small : Bool)
    (h : valid = true → sat = true) :
    Pass (if small then sat else valid) valid (if small then sat else valid) := by
  cases small <;> simp [truthful_small sat valid h, forced_large valid]

theorem cached_no_only_upgrade (yes oldValid newValid : Bool)
    (h : Pass yes oldValid yes) :
    ¬ Pass yes newValid yes ↔ yes = false ∧ oldValid = false ∧ newValid = true := by
  cases yes <;> cases oldValid <;> cases newValid <;> simp_all [Pass]

theorem failure_not_truthful_small (small sat yes valid : Bool)
    (truthful : small = true → yes = sat)
    (validSound : valid = true → sat = true)
    (fail : ¬ Pass yes valid yes) : small = false := by
  cases small <;> cases sat <;> cases yes <;> cases valid <;> simp_all [Pass]

#print axioms truthful_small
#print axioms forced_large
#print axioms two_round_small_or_forced
#print axioms cached_no_only_upgrade
#print axioms failure_not_truthful_small
end Z1437
