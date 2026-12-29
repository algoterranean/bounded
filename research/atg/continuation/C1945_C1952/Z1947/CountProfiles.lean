import Std
namespace Z1947

def ind (b : Bool) : Int := if b then 1 else 0

/-- One integer inclusion-exclusion update for a bad event. -/
theorem bad_event_split (a b : Bool) :
    ind (a && !b) = ind a - ind (a && b) := by
  cases a <;> cases b <;> decide

/-- Bad-event conjunctions are idempotent, so repeated source events
    may be merged without any assumption about probability. -/
theorem event_idempotent (a b : Bool) :
    ind ((a && b) && b) = ind (a && b) := by
  cases a <;> cases b <;> decide

/-- Exact source-equivalent seed events have the same intersection
    with every current count-profile constraint. -/
theorem equivalent_event (a b c : Bool) (h : b = c) :
    ind (a && b) = ind (a && c) := by rw [h]

/-- Basic affine row replacement: a pair of seed equations is
    equivalent to one row and their GF(2) sum. -/
theorem row_replace (x y a b : Bool) :
    (x = a ∧ y = b) ↔ (x = a ∧ Bool.xor x y = Bool.xor a b) := by
  cases x <;> cases y <;> cases a <;> cases b <;> decide

/-- The seed count may ignore deterministic auxiliary field multiplicity
    only when the actual codec has this exact inverse. -/
theorem canonical_seed_unique {S W : Type}
    (decode : S → W) (encode : W → S) (Val : W → Prop)
    (codec : ∀ w, Val w → decode (encode w) = w)
    (u v : W) (hu : Val u) (hv : Val v) (h : encode u = encode v) :
    u = v := by rw [← codec u hu,← codec v hv,h]

#print axioms bad_event_split
#print axioms event_idempotent
#print axioms equivalent_event
#print axioms row_replace
#print axioms canonical_seed_unique
end Z1947
