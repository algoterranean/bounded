import PaperIIPCMSizeSynthesis
import PaperITerminalFormula
namespace A2798
open PaperI.Native PaperI.TerminalFormula ATG.PaperII PCMNativeCert PCMCheckerWord
/-- Different internally quantified degree records for one fixed actual
machine cannot disagree about terminal state. -/
theorem degree_irrelevant {E F : Word} {c c' : Cert} {b b' : Bool}
    (h : decision E F c=some b) (h' : decision E F c'=some b') :
    tau c=tau c' ∧ b=b' := by
  obtain ⟨C,r,Z,hE,hF,hZ,_,_,hs⟩ := decision_sound h
  obtain ⟨C',r',Z',hE',hF',hZ',_,_,hs'⟩ := decision_sound h'
  have hc : C'=C := Option.some.inj (hE'.symm.trans hE)
  have hr : r'=r := Option.some.inj (hF'.symm.trans hF)
  subst C'; subst r'
  obtain ⟨ht,he⟩ := genuine_first_unique hE hZ hZ'
  refine ⟨ht,?_⟩
  rw [hs,hs'] at he
  cases b <;> cases b' <;> simp_all

theorem named_bit_correct {E F : Word} {c : Cert} {b : Bool}
    (fixed : decision E F c=some b)
    (actual : ∃ c' b', decision E F c'=some b' ∧
      (b'=true ↔ ∃ a, RawParser.verify F a=true)) :
    b=true ↔ ∃ a, RawParser.verify F a=true := by
  obtain ⟨c',b',h,correct⟩ := actual
  rw [(degree_irrelevant fixed h).2]
  exact correct

#print axioms degree_irrelevant
#print axioms named_bit_correct
end A2798
