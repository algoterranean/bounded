import CappedTrace

namespace ATG.WidthTwoEnvelope

open ATG.CappedTrace

def isConst (f : Bool→Bool) : Bool := decide (f false = f true)

def swap (f : Bool→Bool) : Bool := f false && !(f true)

theorem constant_action (f : Bool→Bool) (h : isConst f=true) (x : Bool) :
    f x = f false := by
  cases x <;> simp_all [isConst]

theorem nonconstant_action (f : Bool→Bool) (h : isConst f=false) (x : Bool) :
    f x = (x ^^ swap f) := by
  cases x <;> cases h0 : f false <;> cases h1 : f true <;>
    simp [isConst, swap, h0, h1] at *

/-- Latest *boundary after* a constant transition, or zero if absent. -/
def lastReset (maps : Nat→Bool→Bool) : Nat→Nat
  | 0 => 0
  | i+1 => if isConst (maps i) then i+1 else lastReset maps i

theorem lastReset_le (maps : Nat→Bool→Bool) : ∀ i, lastReset maps i≤i := by
  intro i
  induction i with
  | zero => simp [lastReset]
  | succ i ih =>
    cases h : isConst (maps i) <;> simp [lastReset,h] <;> omega

theorem lastReset_mark (maps : Nat→Bool→Bool) : ∀ i,
    lastReset maps i=0 ∨ isConst (maps (lastReset maps i-1))=true := by
  intro i
  induction i with
  | zero => simp [lastReset]
  | succ i ih =>
    cases h : isConst (maps i)
    · simpa [lastReset,h] using ih
    · simp [lastReset,h]

/-- There are no constant transitions at or after the last reset boundary
and strictly before the target time. -/
theorem lastReset_latest (maps : Nat→Bool→Bool) :
    ∀ i j, lastReset maps i≤j → j<i → isConst (maps j)=false := by
  intro i
  induction i with
  | zero => intro j _ hj; omega
  | succ i ih =>
    intro j hlow hhigh
    cases h : isConst (maps i)
    · simp only [lastReset,h,Bool.false_eq_true,if_false] at hlow
      by_cases hj : j=i
      · simpa [hj] using h
      · exact ih j hlow (by omega)
    · have hs : lastReset maps (i+1)=i+1 := by simp [lastReset,h]
      omega

/-- The recursively described boundary is precisely the largest
eligible bounded position, which is how E405 obtains it in the weak
arithmetic proof. -/
theorem lastReset_greatest (maps : Nat→Bool→Bool) (i r : Nat)
    (hr : r≤i) (eligible : r=0 ∨ isConst (maps (r-1))=true) :
    r≤lastReset maps i := by
  by_cases h : r≤lastReset maps i
  · exact h
  · rcases eligible with hz|hc
    · omega
    · have hno := lastReset_latest maps i (r-1) (by omega) (by omega)
      rw [hc] at hno
      contradiction

theorem bounded_max_unique (maps : Nat→Bool→Bool) (i r : Nat)
    (hr : r≤i) (eligible : r=0 ∨ isConst (maps (r-1))=true)
    (maximal : ∀ q, q≤i → (q=0 ∨ isConst (maps (q-1))=true) → q≤r) :
    r=lastReset maps i := by
  exact Nat.le_antisymm (lastReset_greatest maps i r hr eligible)
    (maximal _ (lastReset_le maps i) (lastReset_mark maps i))

def resetValue (maps : Nat→Bool→Bool) (initial : Bool) (r : Nat) : Bool :=
  if r=0 then initial else maps (r-1) false

/-- Exact E405 closed expression using the supplied par parity and
the latest reset boundary. -/
def selected (maps : Nat→Bool→Bool) (par : Nat→Bool)
    (initial : Bool) (i : Nat) : Bool :=
  let r := lastReset maps i
  resetValue maps initial r ^^ par i ^^ par r

theorem selected_initial (maps : Nat→Bool→Bool) (par : Nat→Bool)
    (initial : Bool) :
    selected maps par initial 0=initial := by
  cases h : par 0 <;> cases initial <;>
    simp [selected,lastReset,resetValue,h,Bool.xor]

theorem xor_cancel (v p : Bool) : (v ^^ p ^^ p) = v := by
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem xor_move (v p q s : Bool) :
    (v ^^ (p ^^ s) ^^ q) = ((v ^^ p ^^ q) ^^ s) := by
  cases v <;> cases p <;> cases q <;> cases s <;> decide

/-- The formula satisfies the exact locally supplied transition even
when a step resets to either constant. -/
theorem selected_step (maps : Nat→Bool→Bool) (par : Nat→Bool)
    (initial : Bool) (i : Nat)
    (prefixStep : par (i+1)=(par i ^^ swap (maps i))) :
    selected maps par initial (i+1)=maps i (selected maps par initial i) := by
  cases h : isConst (maps i)
  · have hr : lastReset maps (i+1)=lastReset maps i := by simp [lastReset,h]
    rw [selected, hr, prefixStep, xor_move, ← selected]
    exact (nonconstant_action (maps i) h _).symm
  · have hr : lastReset maps (i+1)=i+1 := by simp [lastReset,h]
    rw [selected,hr,resetValue]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false,
      Nat.add_sub_cancel]
    rw [xor_cancel]
    exact (constant_action (maps i) h _).symm

/-- A finite forward-closed envelope for any type of slots. The slot
map itself is supplied, not a selected path. -/
structure Envelope {C Slot : Type} (initial : C) (next : C→C) (t : Nat) where
  row : Fin (t+1) → Slot → C
  initialSlot : Slot
  move : Fin t → Slot → Slot
  start : row ⟨0, by omega⟩ initialSlot = initial
  closed : ∀ (i : Nat) (hi : i<t) (a : Slot),
    row ⟨i+1, by omega⟩ (move ⟨i,hi⟩ a)=next (row ⟨i,by omega⟩ a)

/-- A rival supplied trace is represented in the closed envelope at
every layer, without constructing any slot sequence. -/
theorem trace_in_envelope {C Slot : Type} {initial : C} {next : C→C} {t : Nat}
    (env : Envelope (Slot := Slot) initial next t) (tr : Trace initial next t) :
    ∀ i : Nat, (hi : i≤t) →
      ∃ a, tr.row ⟨i,by omega⟩=env.row ⟨i,by omega⟩ a := by
  intro i
  induction i with
  | zero =>
    intro hi
    exact ⟨env.initialSlot, tr.start.trans env.start.symm⟩
  | succ i ih =>
    intro hi
    obtain ⟨a,ha⟩ := ih (by omega)
    refine ⟨env.move ⟨i,by omega⟩ a,?_⟩
    rw [tr.step i (by omega),ha,env.closed i (by omega)]

theorem rejecting_envelope_excludes_success {C Slot : Type}
    {initial : C} {next : C→C} {t : Nat}
    (env : Envelope (Slot := Slot) initial next t) (success : C→Prop)
    (reject : ∀ a, ¬ success (env.row ⟨t,by omega⟩ a))
    (tr : Trace initial next t) :
    ¬ success (final tr) := by
  obtain ⟨a,ha⟩ := trace_in_envelope env tr t (by omega)
  change ¬success (tr.row ⟨t,by omega⟩)
  rw [ha]
  exact reject a

/-- Read only supplied finite transition maps, defaulting outside the
range; every selected update is subsequently shown to be in range. -/
def mapAt {C : Type} {initial : C} {next : C→C} {t : Nat}
    (env : Envelope (Slot := Bool) initial next t) (i : Nat) : Bool→Bool :=
  if hi : i<t then env.move ⟨i,hi⟩ else id

/-- A supplied finite par parity table for the swap bits, not
a parity computation asserted available in every weak base. -/
structure ParityTable (maps : Nat→Bool→Bool) (t : Nat) where
  bit : Fin (t+1) → Bool
  zero : bit ⟨0,by omega⟩ = false
  step : ∀ i : Nat, (hi : i<t) →
    bit ⟨i+1,by omega⟩ = (bit ⟨i,by omega⟩ ^^ swap (maps i))

def parityAt {maps : Nat→Bool→Bool} {t : Nat}
    (p : ParityTable maps t) (i : Nat) : Bool :=
  if hi : i≤t then p.bit ⟨i,by omega⟩ else false

theorem parityAt_step {maps : Nat→Bool→Bool} {t : Nat}
    (p : ParityTable maps t) (i : Nat) (hi : i<t) :
    parityAt p (i+1) = (parityAt p i ^^ swap (maps i)) := by
  unfold parityAt
  rw [dif_pos (show i+1≤t by omega),dif_pos (show i≤t by omega)]
  exact p.step i hi

/-- Both current and reset-boundary parity reads are within the supplied
table. In particular the expression never uses the outside fallback
for any old time. -/
theorem parity_reads_in_range {maps : Nat→Bool→Bool} {t : Nat}
    (p : ParityTable maps t) (i : Nat) (hi : i≤t) :
    parityAt p i = p.bit ⟨i,by omega⟩ ∧
    parityAt p (lastReset maps i) = p.bit ⟨lastReset maps i,by
      have h := lastReset_le maps i
      omega⟩ := by
  unfold parityAt
  rw [dif_pos hi,dif_pos (show lastReset maps i≤t from Nat.le_trans (lastReset_le maps i) hi)]
  exact ⟨rfl,rfl⟩

/-- Actual finite trace reconstruction from width-two closed envelope
and supplied swap-parity table, by the latest-reset formula. -/
def reconstruct {C : Type} {initial : C} {next : C→C} {t : Nat}
    (env : Envelope (Slot := Bool) initial next t)
    (p : ParityTable (mapAt env) t) : Trace initial next t where
  row i := env.row i (selected (mapAt env) (parityAt p) env.initialSlot i.val)
  start := by
    rw [selected_initial]
    exact env.start
  step i hi := by
    change env.row ⟨i+1,by omega⟩
      (selected (mapAt env) (parityAt p) env.initialSlot (i+1)) =
      next (env.row ⟨i,by omega⟩
        (selected (mapAt env) (parityAt p) env.initialSlot i))
    rw [selected_step _ _ _ _ (parityAt_step p i hi),mapAt,dif_pos hi]
    exact env.closed i hi _

/-- If every final slot rejects, the reconstructed actual trace fails. -/
theorem recover_failure {C : Type} {initial : C} {next : C→C} {t : Nat}
    (env : Envelope (Slot := Bool) initial next t)
    (p : ParityTable (mapAt env) t)
    (success : C→Prop)
    (reject : ∀ a, ¬ success (env.row ⟨t,by omega⟩ a)) :
    ∃ tr : Trace initial next t, ¬success (final tr) := by
  exact ⟨reconstruct env p, rejecting_envelope_excludes_success env success reject _⟩

end ATG.WidthTwoEnvelope
#print axioms ATG.WidthTwoEnvelope.bounded_max_unique
#print axioms ATG.WidthTwoEnvelope.lastReset_latest
#print axioms ATG.WidthTwoEnvelope.rejecting_envelope_excludes_success
#print axioms ATG.WidthTwoEnvelope.recover_failure
