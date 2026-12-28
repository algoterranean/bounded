import Init
namespace R1683

-- Exact semantic source-tail contradiction under a genuine earlier prefix.
theorem tailNegative {Prefix Tail : Type}
    (goodPrefix : Prefix → Prop) (goodTail : Prefix → Tail → Prop)
    (win : ∀ h z, ¬ (goodPrefix h ∧ goodTail h z))
    (h : Prefix) (hh : goodPrefix h) : ∀ z, ¬ goodTail h z :=
  fun z hz => win h z ⟨hh,hz⟩

-- Any genuine witness lift into that tail turns it into a negative certificate.
theorem tailTransport {A Prefix Tail : Type}
    (valid : A → Prop) (goodPrefix : Prefix → Prop)
    (goodTail : Prefix → Tail → Prop)
    (win : ∀ h z, ¬ (goodPrefix h ∧ goodTail h z))
    (h : Prefix) (hh : goodPrefix h)
    (lift : A → Tail) (hl : ∀ a, valid a → goodTail h (lift a)) :
    ∀ a, ¬ valid a :=
  fun a ha => tailNegative goodPrefix goodTail win h hh (lift a) (hl a ha)

-- Abstract proof-checker simulation: complete terminal/tail source checker
-- joined with baseline EF has the same certificate soundness and simulation
-- given the paper-level actual constructive transform.
inductive Cert (E S : Type) where
  | ef : E → Cert E S
  | source : S → Cert E S

def check {X E S : Type} (e : X → E → Prop)
    (s : X → S → Prop) (x : X) : Cert E S → Prop
  | .ef p => e x p
  | .source p => s x p

def simulate {X E S : Type} (tr : X → S → E) (x : X) : Cert E S → E
  | .ef p => p
  | .source p => tr x p

theorem checkerSimulation {X E S : Type}
    (e : X → E → Prop) (s : X → S → Prop)
    (tr : X → S → E) (correct : ∀ x p, s x p → e x (tr x p))
    (x : X) (p : Cert E S) (hp : check e s x p) :
    e x (simulate tr x p) := by
  cases p with
  | ef p => exact hp
  | source p => exact correct x p hp

-- A hard proof-size cap excludes even existentially chosen candidate witness
-- transports when the fixed simulation has the separately proven cap.
theorem eliminateShortTransport {X E S : Type}
    (e : X → E → Prop) (s : X → S → Prop)
    (lenE : E → Nat) (lenS : S → Nat)
    (tr : X → S → E)
    (correct : ∀ x p, s x p → e x (tr x p))
    (x : X) (m k : Nat)
    (bound : ∀ p, lenS p ≤ m → lenE (tr x p) ≤ k)
    (hard : ∀ q, lenE q ≤ k → ¬ e x q) :
    ∀ p, lenS p ≤ m → ¬ s x p :=
  fun p hp hs => hard (tr x p) (bound p hp) (correct x p hs)

end R1683
#print axioms R1683.tailNegative
#print axioms R1683.tailTransport
#print axioms R1683.checkerSimulation
#print axioms R1683.eliminateShortTransport
