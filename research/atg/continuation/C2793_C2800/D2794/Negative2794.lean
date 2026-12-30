import PaperIIPCMSizeSynthesis
import PaperITerminalFormula

namespace D2794
open PaperI.Native ATG.PaperII ATG.PaperII.PCMNativeCert
open ATG.PaperII.PCMCheckerWord
open PaperI.TerminalFormula

/-- Each supplied native deterministic first-NO record rules out an
earlier/later contradictory YES chronology for the very same code/input. -/
theorem checked_negative_excludes_accept {E F : Word} {c c' : Cert}
    (hno : decision E F c = some false) (hyes : decision E F c' = some true) :
    False := by
  obtain ⟨C,raw,Z,hC,hF,hZ,_,_,h0⟩ := decision_sound hno
  obtain ⟨C',raw',Z',hC',hF',hZ',_,_,h1⟩ := decision_sound hyes
  rw [hC] at hC'
  rw [hF] at hF'
  cases Option.some.inj hC'
  cases Option.some.inj hF'
  obtain ⟨_,hs⟩ := genuine_first_unique hC hZ hZ'
  simp_all

/-- Exact logic of a negative proof: the generator authentically produced
the given formula and an externally sound supplied rejection certificate
is checked on its exact succinct generator input. -/
theorem cr_negative_sound {Input Formula Assignment : Type}
    (Gen : Input → Formula → Prop)
    (Val : Formula → Assignment → Prop) (U : Input → Prop)
    (hU : ∀ i F, Gen i F → ((∃ a, Val F a) → U i))
    (i : Input) (F : Formula) (hgen : Gen i F) (hneg : ¬ U i) :
    ∀ a, ¬Val F a := by
  intro a ha
  exact hneg (hU i F hgen ⟨a,ha⟩)

/-- Cofinite successful signed certificates reduce to positive witness
search when negative instances have a separate computable certifier.
The exact branch and candidate are supplied by the fixed generator. -/
theorem cofinite_positive_failure {Pos good : Nat→Prop}
    (hneg : ∀ m, ¬Pos m → good m)
    (hfail : ∀ N, ∃ m≥N, ¬good m) :
    ∀ N, ∃ m≥N, Pos m ∧ ¬good m := by
  intro N
  obtain ⟨m,hm,h⟩ := hfail N
  exact ⟨m,hm,Classical.byContradiction fun hn=>h (hneg m hn),h⟩

#print axioms checked_negative_excludes_accept
#print axioms cr_negative_sound
#print axioms cofinite_positive_failure
end D2794
