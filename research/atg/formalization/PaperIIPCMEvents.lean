import PaperIIPCM

/-!
Adapter from the actual finite chronological learner event log to the
Paper II PCM finite-count proof. A logAt is a literal List of emitted
records. Log soundness, eventual discovery of actual conflicts, and
eventual numeric output on discovered convergent rows are explicit
hypotheses on the effective dovetailer. This does NOT construct that
universal machine or identify its elementary elapsed-time log.
-/
namespace ATG.PaperII.PCMFiniteLog
open PCMFinite

inductive Event where
  | enumerated (r : Nat)
  | conflict (r j m : Nat)
  | numeric (r j B : Nat)
  deriving DecidableEq

structure Log (C : Nat → Nat → Nat → Prop) (b : Nat → Nat → Option Nat) where
  logAt : Nat → List Event
  prefix_mono : ∀ s t, s ≤ t →
    ∀ e ∈ logAt s, e ∈ logAt t
  conflict_sound : ∀ s r j m, Event.conflict r j m ∈ logAt s → C r j m
  conflict_complete : ∀ r j m, C r j m → ∃ s, Event.conflict r j m ∈ logAt s
  numeric_sound : ∀ s r j B, Event.numeric r j B ∈ logAt s → b r j = some B
  numeric_complete : ∀ r j B, (∃ m, C r j m) → b r j = some B →
    ∃ s, Event.numeric r j B ∈ logAt s
  enum_complete : ∀ r, ∃ s, Event.enumerated r ∈ logAt s

def readNumeric (r j : Nat) : Event → Option Nat
  | .numeric r' j' B => if r=r' ∧ j=j' then some B else none
  | _ => none

theorem readNumeric_exact {r j B : Nat} {e : Event}
    (h : readNumeric r j e = some B) :
    e = Event.numeric r j B := by
  cases e with
  | enumerated k => simp [readNumeric] at h
  | conflict r' j' m => simp [readNumeric] at h
  | numeric r' j' C =>
    simp only [readNumeric] at h
    split at h
    · rename_i he
      rcases he with ⟨hr,hj⟩
      subst r'
      subst j'
      simpa using h
    · contradiction

variable {C : Nat → Nat → Nat → Prop} {b : Nat → Nat → Option Nat}
variable (L : Log C b)

def discovered (r j m s : Nat) : Bool :=
  decide (Event.conflict r j m ∈ L.logAt s)

def answered (r j s : Nat) : Option Nat :=
  (L.logAt s).findSome? (readNumeric r j)

theorem answered_sound {r j s B : Nat} (h : answered L r j s = some B) :
    b r j = some B := by
  obtain ⟨xs,e,ys,he,hr,_⟩ := List.findSome?_eq_some_iff.mp h
  have hem : e ∈ L.logAt s := by rw [he]; simp
  rw [readNumeric_exact hr] at hem
  exact L.numeric_sound s r j B hem

theorem answered_complete {r j B : Nat} (hc : ∃ m, C r j m)
    (hb : b r j = some B) :
    ∃ s, answered L r j s = some B := by
  obtain ⟨s,hs⟩ := L.numeric_complete r j B hc hb
  refine ⟨s,?_⟩
  cases h : answered L r j s with
  | none =>
    have hn := List.findSome?_eq_none_iff.mp h
      (Event.numeric r j B) hs
    simp [readNumeric] at hn
  | some B' =>
    have h' := answered_sound L h
    rw [hb] at h'
    simpa using h'.symm

/-- The actual finite-log adapter supplies the previously abstract Events
    interface. No assumption about a polynomial common waiting time. -/
def toEvents : Events C b where
  discover := discovered L
  answer := answered L
  enumAt r s := decide (Event.enumerated r ∈ L.logAt s)
  discover_sound := by
    intro r j m s h
    exact L.conflict_sound s r j m (by simpa [discovered] using h)
  discover_complete := by
    intro r j m h
    obtain ⟨s,hs⟩ := L.conflict_complete r j m h
    exact ⟨s,by simpa [discovered] using hs⟩
  answer_sound := fun _ _ _ _ h => answered_sound L h
  answer_complete := fun _ _ _ hc hb => answered_complete L hc hb
  enum_eventually := by
    intro r
    obtain ⟨s,hs⟩ := L.enum_complete r
    exact ⟨s,fun t ht => by simpa using L.prefix_mono s t ht _ hs⟩

#print axioms readNumeric_exact
#print axioms answered_sound
#print axioms answered_complete
#print axioms toEvents

end ATG.PaperII.PCMFiniteLog
