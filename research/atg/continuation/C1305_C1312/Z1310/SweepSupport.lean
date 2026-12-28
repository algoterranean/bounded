import Std
set_option autoImplicit false
namespace Z1310

-- Local source of a virtual head flag: move by at most one, clamp left.
def moved (h : Nat) (move : Nat) : Nat := h + move - 1

theorem local_head_source (h j move : Nat) (hmove : move ≤ 2)
    (dest : moved h move = j) : h ≤ j+1 ∧ j ≤ h+1 := by
  simp only [moved] at dest
  omega

-- The deterministic motion projection remains independent of a choice of
-- hidden data when the same physical movement tuple is issued.
theorem equal_motion (h h' act act' : Nat)
    (eh : h=h') (ea : act=act') :
    moved h act = moved h' act' := by rw [eh,ea]

def advance {S : Type} (step : S → S) : Nat → S → S
  | 0,s => s
  | t+1,s => step (advance step t s)

-- Freezing after virtual terminal cannot modify a terminal result while
-- scheduled physical sweeps continue.
theorem freeze_terminal {S : Type} (step : S → S) (terminal : S → Bool)
    (s : S) (h : terminal s = true) (t : Nat) :
    advance (fun x => if terminal x then x else step x) t s = s := by
  induction t with
  | zero => rfl
  | succ t ih => simp [advance, ih, h]

-- Projected reply can depend on schedule and visible answer without
-- hidden dictionary construction; equal visible inputs imply equal reply.
theorem projected_same {Key Ans Obs : Type}
    (obs : Key → Obs) (sem1 sem2 : Key → Ans) (f : Key)
    (h : sem1 f = sem2 f) :
    (sem1 f, obs f) = (sem2 f, obs f) := by rw [h]

#print axioms local_head_source
#print axioms equal_motion
#print axioms freeze_terminal
#print axioms projected_same
end Z1310
