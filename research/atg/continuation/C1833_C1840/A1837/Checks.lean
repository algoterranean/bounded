import Std
namespace A1837
structure Message where
  kind : Bool
  bound : Nat
  digest : Nat
  deriving DecidableEq

theorem different_bound (b b' d d' : Nat) (h : b' < b) :
    Message.mk true b d ≠ Message.mk true b' d' := by
  intro he
  have he' := congrArg Message.bound he
  simp at he'
  omega

theorem different_kind (b b' d d' : Nat) :
    Message.mk true b d ≠ Message.mk false b' d' := by
  intro he
  have he' := congrArg Message.kind he
  contradiction

theorem no_short (b cap d : Nat) (accept : Message → Prop)
    (h : cap < b)
    (only : ∀ m, accept m → m = Message.mk true b d)
    (b' d' : Nat) (h' : b' ≤ cap) :
    ¬ accept (Message.mk true b' d') := by
  intro ha
  exact different_bound b b' d d' (by omega) (only _ ha).symm

theorem global_guard (a : Message) (satK : Prop)
    (accept : Message → Prop)
    (safe : accept a → ¬ satK) (h : satK) : ¬ accept a := by
  intro ha
  exact safe ha h

#print axioms different_bound
#print axioms different_kind
#print axioms no_short
#print axioms global_guard
end A1837
