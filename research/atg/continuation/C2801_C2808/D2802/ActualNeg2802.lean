import PaperIIPCMNativeCert
import PaperIIConePack

namespace D2802
open PaperI.Native ATG.PaperII ATG.PaperII.PCMNativeCert

/-- Concrete ordinary supplied native generated formula certificate;
the time budget is binary value 2^ell, not a materialized tape. -/
def generated (p m F : Word) (ell : Nat) (c : Cert) : Bool :=
  (search p m c == some F) && decide (tau c ≤ 2^ell)

def binaryValue : Word → Nat
  | [] => 0
  | v::vs => (if v then 1 else 0)+2*binaryValue vs

def actualInput (p x : Word) (ell : Nat) : Word :=
  ConePack.encode [p,x,List.replicate ell true]

/-- Actual compact parameter and generation receipt are bound to
the exact same input of the universal decision code. -/
def negativeRecord (p m F B x : Word) (ell : Nat)
    (gen neg : Cert) : Bool :=
  m.all id && decide (0 < m.length) &&
  decide (m.length = binaryValue x) && decide (m.length ≤ 2^ell) &&
  generated p m F ell gen &&
  (decision B (actualInput p x ell) neg == some false)

theorem generated_sound {p m F : Word} {ell : Nat} {c : Cert}
    (hg : generated p m F ell c = true) :
    ∃ C raw Z, parseMarked .search p = some C ∧
      unmark m = some raw ∧ firstTerminalRows .search C raw (tau c) Z ∧
      (Z.getD (tau c) (initial .search (some C) (tau c))).state = C.q ∧
      (Z.getD (tau c) (initial .search (some C) (tau c))).output = F ∧
      tau c ≤ 2^ell := by
  have h : search p m c = some F ∧ tau c ≤ 2^ell := by
    simpa [generated] using hg
  obtain ⟨C,raw,Z,hC,hr,hZ,_,_,ha,hout⟩ := search_sound h.1
  exact ⟨C,raw,Z,hC,hr,hZ,ha,hout,h.2⟩

theorem offered_negative_sound {p m F B x : Word} {ell : Nat}
    {gen neg : Cert}
    (hrec : negativeRecord p m F B x ell gen neg = true)
    (hU : m.all id = true → 0 < m.length →
      m.length = binaryValue x → m.length ≤ 2^ell →
      generated p m F ell gen = true →
      ∀ a, RawParser.verify F a = true →
        decision B (actualInput p x ell) neg ≠ some false) :
    ∀ a, RawParser.verify F a ≠ true := by
  have h : ((((m.all id = true ∧ 0 < m.length) ∧
      m.length = binaryValue x) ∧ m.length ≤ 2^ell) ∧
      generated p m F ell gen = true) ∧
      decision B (actualInput p x ell) neg = some false := by
    simpa [negativeRecord] using hrec
  intro a ha
  exact hU h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2
    h.1.1.2 h.1.2 a ha h.2

/-- One valid externally sound negative proof candidate as a deterministic
FP procedure already suffices to decide the represented SAT truth. -/
theorem negative_decider {I CertT : Type} (Sat : I→Prop)
    (Verify : I→CertT→Bool) (produce : I→CertT)
    (sound : ∀ i c, Verify i c = true → ¬Sat i)
    (complete : ∀ i, ¬Sat i → Verify i (produce i) = true) :
    ∀ i, Sat i ↔ Verify i (produce i) = false := by
  intro i
  constructor
  · intro hs
    cases h : Verify i (produce i)
    · rfl
    · exact False.elim (sound i (produce i) h hs)
  · intro hv
    apply Classical.byContradiction
    intro hn
    have hh := complete i hn
    simp_all

/-- If winning is a finite disjunction, introducing a discarded query
cannot destroy winning. A universal claim about every winning source's
queries must also apply to the inserted arbitrary challenge. -/
theorem ignored_query {Winning : Prop} (h : Winning) (Other : Prop) :
    Other ∨ Winning := Or.inr h

#print axioms generated_sound
#print axioms offered_negative_sound
#print axioms negative_decider
#print axioms ignored_query
end D2802
