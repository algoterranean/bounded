import GuardedSubpowerSampling
import PaperIAdviceTheory

/-! Actual full separately fixed subpower grant class for the literal
terminal sentences. Guard formulas are countable; choose a standard
subpower envelope per admissible guard and every polynomial budget
degree, then diagonalize one cap. -/
namespace ATG.GuardedSubpowerDiagonal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceAppointment
open ATG.GuardedAdviceEncoding ATG.GuardedSquareSeed
open PaperI.AdviceGrant PaperI.AdviceTheory PaperI.ActualDecisionSyntax PaperI.SubpowerAvoidance
noncomputable section
set_option maxHeartbeats 1000000

/-- Literal pure bounded guards whose actual elapsed time, on standard
environments of budget u, is bounded by a standard subpower envelope.
This includes arbitrary pure time graphs with bounded auxiliary data. -/
def subpowerGuards (g : Formula) : Prop :=
  ∃ f : Nat→Nat,TimeEnvelope g f ∧ StandardSubpower f

def chosenEnvelope (g : Formula) : Nat→Nat := by
  classical
  exact if h : subpowerGuards g then Classical.choose h else fun _=>0

theorem chosenEnvelope_correct (g : Formula) (hg : subpowerGuards g) :
    TimeEnvelope g (chosenEnvelope g) := by
  unfold chosenEnvelope;rw [dif_pos hg]
  exact (Classical.choose_spec hg).1

theorem chosenEnvelope_subpower (g : Formula) : StandardSubpower (chosenEnvelope g) := by
  classical
  unfold chosenEnvelope
  by_cases hg : subpowerGuards g
  · rw [dif_pos hg];exact (Classical.choose_spec hg).2
  · rw [dif_neg hg]
    intro d
    refine ⟨1,fun u hu=>?_⟩
    cases d <;> simp [hu]

def guardSample (j t : Nat) : Nat :=
  let pair:=(Encodable.decode (α:=Formula×Nat) j).getD (.truth,0)
  chosenEnvelope pair.1 ((2^(2*t)+2)^pair.2)

theorem guardSample_subpower (j : Nat) : SampleSubpower (guardSample j) := by
  let pair:=(Encodable.decode (α:=Formula×Nat) j).getD (.truth,0)
  exact sample_polynomial_budget (chosenEnvelope pair.1) (chosenEnvelope_subpower pair.1) pair.2

theorem guardSample_at (g : Formula) (d t : Nat) :
    guardSample (Encodable.encode (g,d)) t=chosenEnvelope g ((2^(2*t)+2)^d) := by
  simp [guardSample,Encodable.encodek]

theorem sq_growth (p : Nat) (H : Nat→Nat) {q : Nat}
    (x : Nat→SGen q) (ts : Nat→List Nat)
    (hx : ∀ i,i≤budget (x i)) (ha : ∀ i j,(ts i).getD j 0≤time (x i)) :
    HullGrowth (sqSeed p H x ts) := by
  let G:=sqSeed p H x ts
  apply hull_growth G
  · intro k
    apply (eventually_above (26*k+q+5)).mono
    intro i hi
    let t:=budget (x i)
    have ht : 26*k+q+5≤t := hi.le.trans (hx i)
    have he : (x i).val.2.length=2^t+q := by simpa [t,budget] using (x i).property
    change packSize (x i).val.2.length k≤2^(2*t)+2
    rw [he]
    exact subpower_pack_fit q k t ht
  · exact Filter.Eventually.of_forall fun i j=>ha i j

theorem sq_cap_chosen (p : Nat) {q : Nat}
    (x : Nat→SGen q) (ts : Nat→List Nat) (hx : ∀ i,i≤budget (x i))
    (g : Formula) (d : Nat) :
    let G:=sqSeed p (diagonalCap guardSample) x ts
    ∀ᶠ i in (U : Filter Nat),
      chosenEnvelope g ((G.host i+2)^d)≤G.cap (G.host i) := by
  dsimp only
  obtain ⟨a,ha⟩:=diagonalCap_dominates guardSample guardSample_subpower (Encodable.encode (g,d))
  apply (eventually_above a).mono
  intro i hi
  let t:=budget (x i)
  have ht : a≤t := hi.le.trans (hx i)
  have h:=ha t ht
  rw [guardSample_at] at h
  exact h

/-- The actual unlike-prime terminal obstruction holds in one literal model
of V0, all positive powers of the prime anchor (including their actual
native scan axioms), all standard-true pure bounded universal matrices, and
EVERY separately fixed legal native grant admitting a standard subpower
envelope. No fixed stretched-power upper restriction remains. -/
theorem actual_full_subpower_countermodel (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ∃ G : AdviceSeed, G.m=p ∧ Satisfies (hull G) (theory p subpowerGuards) ∧
      (∀ n s,¬Holds (hull G) n s UDecFormula) ∧
      (∀ n s,¬Holds (hull G) n s TDecFormula) := by
  let H:=diagonalCap guardSample
  have hH : SubpowerCap H := diagonalCap_subpower guardSample guardSample_subpower
  obtain ⟨x,ts,hx,ha,hV,hmod,hnative,hU,hnoU,hnoT⟩:=
    arbitrary_subpower_terminal_countermodel p q hpq H hH
  let G:=sqSeed p H x ts
  have hgrowth := sq_growth p H x ts hx ha
  have hm : 0<G.m := (Fact.out : Nat.Prime p).pos
  have hcap : ∀ g,subpowerGuards g→CapAdequate G g := by
    intro g hg
    exact adequate_of_envelope G hgrowth g (chosenEnvelope g) (chosenEnvelope_correct g hg)
      (sq_cap_chosen p x ts hx g)
  exact ⟨G,rfl,hull_satisfies_theory G hm subpowerGuards hcap,hnoU,hnoT⟩

theorem actual_full_subpower_nonproof (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ¬Provable (theory p subpowerGuards) UDecFormula ∧
    ¬Provable (theory p subpowerGuards) TDecFormula := by
  obtain ⟨G,_,hT,hU,hnoT⟩:=actual_full_subpower_countermodel p q hpq
  let n : NEnv (hull G):=fun _=>(hull G).zero
  let s : SEnv (hull G):=fun _=>defaultStr G
  exact ⟨countermodel_nonproof _ hT n s (hU n s),countermodel_nonproof _ hT n s (hnoT n s)⟩

#print axioms chosenEnvelope_correct
#print axioms chosenEnvelope_subpower
#print axioms guardSample_subpower
#print axioms guardSample_at
#print axioms sq_growth
#print axioms sq_cap_chosen
#print axioms actual_full_subpower_countermodel
#print axioms actual_full_subpower_nonproof
end
end ATG.GuardedSubpowerDiagonal
