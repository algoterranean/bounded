import CappedTrace

namespace ATG.CheckpointProjection
open ATG.CappedTrace

def preamble (N : Nat) := 2*N+3
def roundLength (N : Nat) := 2*N+2
def stop (N : Nat) := preamble N + N*roundLength N

/-- The h-th original checkpoint in the rectangular schedule. -/
def checkpoint (N h : Nat) : Nat :=
  if h=0 then preamble N
  else preamble N + ((h-1)/N)*roundLength N + ((h-1)%N+1)

/-- Explicit division witness for a positive old-row ordinal. -/
theorem checkpoint_decomp (N h : Nat) (hN : 0<N) (hh : 0<h)
    (hbound : h≤N*N) :
    ∃ i j, i<N ∧ 1≤j ∧ j≤N ∧ h=i*N+j ∧
      checkpoint N h = preamble N+i*roundLength N+j := by
  let i := (h-1)/N
  let j := (h-1)%N+1
  have hi : i<N := (Nat.div_lt_iff_lt_mul hN).mpr (by omega)
  have hj : (h-1)%N<N := Nat.mod_lt _ hN
  have hj' : j≤N := by dsimp [j]; omega
  have ht := Nat.div_add_mod (h-1) N
  have ht' : i*N+j=h := by
    dsimp [i,j]
    rw [Nat.mul_comm ((h-1)/N) N]
    omega
  refine ⟨i,j,hi,by dsimp [j]; omega,hj',ht'.symm,?_⟩
  simp [checkpoint, Nat.ne_of_gt hh, i,j]

theorem checkpoint_in_range (N h : Nat) (hN : 0<N) (hh : h≤N*N) :
    checkpoint N h ≤ stop N := by
  by_cases hz : h=0
  · simp [checkpoint,hz,stop]
  · obtain ⟨i,j,hi,_,hj,_,he⟩ := checkpoint_decomp N h hN (by omega) hh
    rw [he]
    have hmul : (i+1)*roundLength N ≤ N*roundLength N :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at hmul
    have hd : N ≤ roundLength N := by unfold roundLength; omega
    unfold stop
    omega

/-- Every checked physical update of an active or reset phase fits
inside the explicit supplied physical prefix. -/
theorem round_access_bounds (N i j : Nat) (hi : i<N)
    (hj : j<roundLength N) :
    preamble N+i*roundLength N+j+1 ≤ stop N := by
  have hm : (i+1)*roundLength N ≤ N*roundLength N :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hm
  unfold stop
  omega

/-- A supplied physical table has at least the rows up to the stop.
Projection is a total read function, but all certified accesses are
within the supplied table. -/
def view {P C : Type} (N : Nat) (physical : Fin (stop N+1) → P)
    (project : P→C) (fallback : C) (i : Nat) : C :=
  if h : i≤stop N then project (physical ⟨i, by omega⟩) else fallback

theorem checkpoint_read {P C : Type} (N h : Nat) (hN : 0<N) (hh : h≤N*N)
    (physical : Fin (stop N+1) → P) (project : P→C) (fallback : C) :
    view N physical project fallback (checkpoint N h) =
      project (physical ⟨checkpoint N h, by
        have hb := checkpoint_in_range N h hN hh
        omega⟩) := by
  unfold view
  rw [dif_pos (checkpoint_in_range N h hN hh)]

/-- Reference recurrence used only to prove extensional correctness of
the supplied projection, not to construct a missing physical run. -/
def run {C : Type} (initial : C) (next : C→C) : Nat → C
  | 0 => initial
  | i+1 => next (run initial next i)

/-- Exactly N active rows of a round carry out the corresponding old
transitions. The hypotheses concern one physical update at a time. -/
theorem active_block {C : Type} (N i : Nat) (initial : C) (next : C→C)
    (read : Nat→C)
    (base : read (preamble N+i*roundLength N)=run initial next (i*N))
    (active : ∀ j, j<N →
      read (preamble N+i*roundLength N+j+1) =
        next (read (preamble N+i*roundLength N+j))) :
    ∀ j, j≤N →
      read (preamble N+i*roundLength N+j) = run initial next (i*N+j) := by
  intro j
  induction j with
  | zero => intro _; simpa using base
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    rw [show preamble N+i*roundLength N+(j+1) = preamble N+i*roundLength N+j+1 by omega,
      show i*N+(j+1) = i*N+j+1 by omega, active j (by omega), hprev]
    rfl

/-- Each of the N+2 reset rows stutters in every old field. This lemma
propagates equality through the reset; it does not assume the
round-end checkpoint equality. -/
theorem reset_block {C : Type} (N i : Nat) (read : Nat→C)
    (reset : ∀ j, j<N+2 →
      read (preamble N+i*roundLength N+N+j+1) =
        read (preamble N+i*roundLength N+N+j)) :
    ∀ j, j≤N+2 →
      read (preamble N+i*roundLength N+N+j) =
        read (preamble N+i*roundLength N+N) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [show preamble N+i*roundLength N+N+(j+1) =
      preamble N+i*roundLength N+N+j+1 by omega, reset j (by omega), ih (by omega)]

/-- Round-start invariant, including the final stop instant after the
last reset. -/
theorem round_start {C : Type} (N : Nat) (initial : C) (next : C→C)
    (read : Nat→C)
    (init : read (preamble N)=initial)
    (active : ∀ i, i<N → ∀ j, j<N →
      read (preamble N+i*roundLength N+j+1) =
        next (read (preamble N+i*roundLength N+j)))
    (reset : ∀ i, i<N → ∀ j, j<N+2 →
      read (preamble N+i*roundLength N+N+j+1) =
        read (preamble N+i*roundLength N+N+j)) :
    ∀ i, i≤N →
      read (preamble N+i*roundLength N)=run initial next (i*N) := by
  intro i
  induction i with
  | zero => intro _; simpa [run] using init
  | succ i ih =>
    intro hi
    have hi' : i<N := by omega
    have hbase := ih (by omega)
    have ha := active_block N i initial next read hbase (active i hi') N (by omega)
    have hz := reset_block N i read (reset i hi') (N+2) (by omega)
    have htime : preamble N+(i+1)*roundLength N =
      preamble N+i*roundLength N+N+(N+2) := by
      rw [Nat.succ_mul]
      unfold roundLength
      omega
    rw [htime,hz,ha,Nat.succ_mul]

/-- Exact checkpoint invariant for every old step, including step zero
and the inclusive quadratic endpoint. -/
theorem checkpoint_correct {C : Type} (N : Nat) (hN : 0<N)
    (initial : C) (next : C→C) (read : Nat→C)
    (init : read (preamble N)=initial)
    (active : ∀ i, i<N → ∀ j, j<N →
      read (preamble N+i*roundLength N+j+1) =
        next (read (preamble N+i*roundLength N+j)))
    (reset : ∀ i, i<N → ∀ j, j<N+2 →
      read (preamble N+i*roundLength N+N+j+1) =
        read (preamble N+i*roundLength N+N+j)) :
    ∀ h, h≤N*N → read (checkpoint N h)=run initial next h := by
  intro h hh
  by_cases hz : h=0
  · simpa [checkpoint,hz,run] using init
  · obtain ⟨i,j,hi,_,hj,he,hc⟩ := checkpoint_decomp N h hN (by omega) hh
    have hbase := round_start N initial next read init active reset i (by omega)
    rw [hc,he]
    exact active_block N i initial next read hbase (active i hi) j hj

/-- The old finite trace is made by reading the supplied physical
checkpoints, not by returning the independently defined reference run. -/
def projectTrace {P C : Type} (N : Nat) (hN : 0<N)
    (physical : Fin (stop N+1) → P) (project : P→C)
    (initial : C) (next : C→C)
    (init : view N physical project initial (preamble N)=initial)
    (active : ∀ i, i<N → ∀ j, j<N →
      view N physical project initial (preamble N+i*roundLength N+j+1) =
        next (view N physical project initial (preamble N+i*roundLength N+j)))
    (reset : ∀ i, i<N → ∀ j, j<N+2 →
      view N physical project initial (preamble N+i*roundLength N+N+j+1) =
        view N physical project initial (preamble N+i*roundLength N+N+j)) :
    Trace initial next (N*N) where
  row h := view N physical project initial (checkpoint N h.val)
  start := by simpa [checkpoint] using init
  step i hi := by
    change view N physical project initial (checkpoint N (i+1)) =
      next (view N physical project initial (checkpoint N i))
    rw [checkpoint_correct N hN initial next _ init active reset (i+1) (by omega),
      checkpoint_correct N hN initial next _ init active reset i (by omega)]
    rfl

/-- The stop follows the final stuttering reset, so the old projected
trace's last row equals the old state read at the physical stop. -/
theorem stop_equals_projected {P C : Type} (N : Nat) (hN : 0<N)
    (physical : Fin (stop N+1) → P) (project : P→C)
    (initial : C) (next : C→C)
    (init : view N physical project initial (preamble N)=initial)
    (active : ∀ i, i<N → ∀ j, j<N →
      view N physical project initial (preamble N+i*roundLength N+j+1) =
        next (view N physical project initial (preamble N+i*roundLength N+j)))
    (reset : ∀ i, i<N → ∀ j, j<N+2 →
      view N physical project initial (preamble N+i*roundLength N+N+j+1) =
        view N physical project initial (preamble N+i*roundLength N+N+j)) :
    final (projectTrace N hN physical project initial next init active reset) =
      view N physical project initial (stop N) := by
  change view N physical project initial (checkpoint N (N*N)) =
    view N physical project initial (stop N)
  rw [checkpoint_correct N hN initial next _ init active reset (N*N) (by omega)]
  exact (round_start N initial next _ init active reset N (by omega)).symm

/-- Supplied decision error transfers to a positive old failure.
The verifier equivalence and its no-timeout/YES soundness obligations
are hypotheses about the actual supplied physical computation. -/
theorem decision_error_projects {P C : Type} (N : Nat) (hN : 0<N)
    (physical : Fin (stop N+1) → P) (project : P→C)
    (initial : C) (next : C→C)
    (init : view N physical project initial (preamble N)=initial)
    (active : ∀ i, i<N → ∀ j, j<N →
      view N physical project initial (preamble N+i*roundLength N+j+1) =
        next (view N physical project initial (preamble N+i*roundLength N+j)))
    (reset : ∀ i, i<N → ∀ j, j<N+2 →
      view N physical project initial (preamble N+i*roundLength N+N+j+1) =
        view N physical project initial (preamble N+i*roundLength N+N+j))
    (positive : Prop) (success : C→Prop) (verdict : Option Bool)
    (halts : verdict ≠ none)
    (yesCheck : verdict = some true ↔ success (view N physical project initial (stop N)))
    (sound : success (view N physical project initial (stop N)) → positive)
    (error : verdict=none ∨ (verdict=some true ∧ ¬positive) ∨
      (verdict=some false ∧ positive)) :
    positive ∧ ∃ tr : Trace initial next (N*N), ¬success (final tr) := by
  rcases error with h | ⟨hy,hn⟩ | ⟨hf,hp⟩
  · exact False.elim (halts h)
  · exact False.elim (hn (sound (yesCheck.mp hy)))
  · refine ⟨hp, projectTrace N hN physical project initial next init active reset, ?_⟩
    rw [stop_equals_projected N hN physical project initial next init active reset]
    intro hs
    have hy := yesCheck.mpr hs
    rw [hf] at hy
    contradiction

end ATG.CheckpointProjection
#print axioms ATG.CheckpointProjection.decision_error_projects
#print axioms ATG.CheckpointProjection.checkpoint_in_range
#print axioms ATG.CheckpointProjection.projectTrace
#print axioms ATG.CheckpointProjection.stop_equals_projected
