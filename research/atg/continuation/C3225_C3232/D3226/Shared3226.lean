import Std
namespace ATG.Shared3226

def addr (cell offset : Nat) := 1+6*cell+offset

theorem next_marker (i o : Nat) : addr i o+6=addr (i+1) o := by
  unfold addr; omega

theorem prev_marker (i o : Nat)(hi:0<i) : addr i o-6=addr (i-1) o := by
  unfold addr; omega

theorem marker_distinct (i j : Nat)(o p : Nat)(ho:o<6)(hp:p<6)
    (h:addr i o=addr j p) : i=j ∧ o=p := by
  unfold addr at h
  omega

theorem raw_move_clamp (n i : Nat)(a:Nat)(hi:i≤n+1) :
    min (n+1) (i+a-1)≤n+1 := Nat.min_le_left _ _

-- A complete virtual step uses a bounded number of scans of the shared
-- block tape, whose represented cell count grows at most once per step.
-- This is arithmetic accounting, not a formal native compiler.
def phaseBudget (n t : Nat) := 100*(n+t+3)
def runBudget (n t : Nat) := 100*(n+t+3)*(t+1)

theorem per_step_budget (n t i : Nat)(hi:i≤t) :
    phaseBudget n i≤phaseBudget n t := by
  unfold phaseBudget
  omega

theorem summed_budget (n t : Nat) :
    phaseBudget n t*(t+1)=runBudget n t := rfl

#print axioms next_marker
#print axioms prev_marker
#print axioms marker_distinct
#print axioms raw_move_clamp
#print axioms per_step_budget
#print axioms summed_budget
end ATG.Shared3226
