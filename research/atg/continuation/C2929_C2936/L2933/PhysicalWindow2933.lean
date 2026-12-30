import Unclocked2933
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The exact piece of physical Q before outer tuple serialization.
-- TRUE has a separately represented SAT witness, FALSE rejects the
-- actual submitted challenge, both give actual firstRecord/clock fields.
def SignedPhysical2933(e z d w:A.α):Prop:=
  (ClockedTerminalI M true e z d ∧ ∃a,Check A P rawCheckD (rawEnv A z a))∨
  (ClockedTerminalI M false e z d ∧ ¬Check A P rawCheckD (rawEnv A z w))

include P in
theorem correctWindow2933(e:A.α)
    (h:∀z,Check A P markCheckD (fun _=>z)→
      (UnclockedTerminal2933 A P true e z∧NumericSat A P z)∨
      (UnclockedTerminal2933 A P false e z∧¬NumericSat A P z)):
    ∀N,∃D,leP A (oneA A) D∧∀z,leP A ((M).length z) N→
      Check A P markCheckD (fun _=>z)→
      ∀w,SignedPhysical2933 A P e z D w:=by
  have htot:∀z,∃d,leP A (oneA A) d∧¬NumericBad A P e d z:=
    fun z=>(correctUnclockedIff2933 A P e z).mpr (h z)
  intro N
  obtain ⟨Y,hY,_⟩:=pow_graph_total_unique A P (twoA A) N
  obtain ⟨D,hd,hg⟩:=nativeFiniteDegree2925 A P e htot Y
  refine ⟨D,hd,?_⟩
  intro z hz hm w
  have hzY:ltP A z Y:=length_numeric_bound A P z N Y hY hz
  have hgood:(NumericTerminal A P true e z D∧NumericSat A P z)∨
      (NumericTerminal A P false e z D∧¬NumericSat A P z):=
    Classical.byContradiction (fun hn=>hg z hzY ⟨hm,hn⟩)
  rcases hgood with ⟨ht,hs⟩|⟨ht,hs⟩
  · exact Or.inl ⟨(numeric_terminal_exact A P _ _ _ _).mp ht,hs⟩
  · exact Or.inr ⟨(numeric_terminal_exact A P _ _ _ _).mp ht,fun hw=>hs ⟨w,hw⟩⟩

#print axioms correctWindow2933
end ATG.PAResearch.L2781
