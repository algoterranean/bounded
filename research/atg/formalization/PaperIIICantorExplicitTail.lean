import PaperIIICantorActualFiniteQueries
import PaperIIIActualMixedBoolean

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms
open ATGPaperIIIActualMixedCut
open Set
noncomputable section
set_option maxHeartbeats 3000000

/-- Every rational probe that is below the limit stays admitted for
n ≥ its denominator. Uniform, discrete bound rather than choice from
topological convergence. -/
theorem fiber_probe_persists (a:SideProbe) (n:Nat) (hn:a.2.d≤n)
    (ha : sideAdmitted (frontierPoint (1/4)).1 (frontierPoint (1/4)).2 a) :
    sideAdmitted (frontierPoint (fiberIndex n)).1 (frontierPoint (fiberIndex n)).2 a := by
  rcases a with ⟨b,z⟩
  have hd : (0:ℝ)<z.d := by exact_mod_cast z.den_pos
  have hN : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hdn : (z.d:ℝ)≤n := by exact_mod_cast hn
  cases b
  · change z.rate < 1-1/4 at ha
    change z.rate < 1-fiberIndex n
    have hc : z.a * 4 < 3*z.d := by
      have h₁ : (z.a:ℝ)/z.d < (3/4:ℝ) := by
        unfold Probe.rate rate at ha
        linarith
      have h₂ := (div_lt_iff₀ hd).mp h₁
      have h₃ : (z.a:ℝ)*4 < 3*(z.d:ℝ) := by linarith
      exact_mod_cast h₃
    have hc' : 4*z.a+1≤3*z.d := by omega
    have hgap : (z.a:ℝ)/z.d + 1/(4*(z.d:ℝ))≤3/4 := by
      have hcc : 4*(z.a:ℝ)+1≤3*(z.d:ℝ) := by exact_mod_cast hc'
      rw [show (1:ℝ)/(4*(z.d:ℝ))=(1/4)/(z.d:ℝ) by ring,←add_div,
        div_le_iff₀ hd]
      linarith
    have hdecay : (1/40:ℝ)/(n+1)<1/(4*(z.d:ℝ)) := by
      rw [div_lt_div_iff₀ hN (by positivity)]
      nlinarith
    unfold fiberIndex Probe.rate rate
    linarith
  · change z.rate < (1/4:ℝ) at ha
    change z.rate < fiberIndex n
    exact ha.trans (fiberIndex_bounds n).1

def probeDenBound (L:List SideProbe) : Nat :=
  (L.map (fun a=>a.2.d)).sum

theorem probeDenBound_sound (L:List SideProbe) (a:SideProbe) (ha:a∈L) :
    a.2.d≤probeDenBound L := by
  unfold probeDenBound
  apply List.single_le_sum (fun x _=>Nat.zero_le x)
  exact List.mem_map_of_mem ha

theorem fiber_support_persists (L:List SideProbe) (n:Nat)
    (hn:probeDenBound L≤n) (h:frontierPoint (1/4)∈conjRegion L) :
    frontierPoint (fiberIndex n)∈conjRegion L := by
  intro a ha
  exact fiber_probe_persists a n ((probeDenBound_sound L a ha).trans hn) (h a ha)

/-- Given finite used source grants of a proof, its persistence cutoff is
explicitly computable from their integer denominators. -/
theorem cantorFiber_explicit_proof_tail (p q:Nat) (z:FullFormula)
    (h:mixedPointTheory p q (frontierPoint (1/4)) z) :
    ∃ L:List SideProbe, frontierPoint (1/4)∈conjRegion L ∧
      Provable (closedSeed V0.Axiom) (.implies (usedConj p q L) z) ∧
      ∀ n≥probeDenBound L,mixedPointTheory p q (frontierPoint (fiberIndex n)) z := by
  obtain ⟨L,hL,hD⟩:=finite_point_conj p q (frontierPoint (1/4)) z h.2
  refine ⟨L,hL,hD,fun n hn=>⟨h.1,?_⟩⟩
  have hhL:=fiber_support_persists L n hn hL
  apply Derives.impE
  · exact derives_mono (fun _ hx=>by
      obtain ⟨w,hw,rfl⟩:=hx
      exact ⟨w,Or.inl hw,rfl⟩) hD
  · apply conjunction_intro
    intro x hx
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
    exact .axiomOf (sideGrant_ax p q _ _ 0 a (hhL a ha))

/-- Direct finite-support cutoff for all finite Boolean queries, not
requiring any proof search. The valuation ordering constraints are
constant; only the mandatory positive probe truths can change. -/
theorem cantorFiber_boolean_compatible_tail (e:BooleanProbeExpr) (v:SideProbe→Prop)
    (n:Nat) (hn:probeDenBound e.support≤n)
    (h:e.compatible (frontierPoint (fiberIndex n)).1 (frontierPoint (fiberIndex n)).2 v) :
    e.compatible (frontierPoint (1/4)).1 (frontierPoint (1/4)).2 v := by
  refine ⟨⟨?_,h.1.2⟩,⟨?_,h.2.2⟩⟩
  · intro z hz
    have hs:=((e.mem_negSet v false z).mp hz).1
    apply le_of_not_gt
    intro hh
    have ha := fiber_probe_persists (false,z) n
      ((probeDenBound_sound _ _ hs).trans hn) hh
    exact (not_lt_of_ge (h.1.1 z hz)) ha
  · intro z hz
    have hs:=((e.mem_negSet v true z).mp hz).1
    apply le_of_not_gt
    intro hh
    have ha := fiber_probe_persists (true,z) n
      ((probeDenBound_sound _ _ hs).trans hn) hh
    exact (not_lt_of_ge (h.2.1 z hz)) ha

#print axioms fiber_probe_persists
#print axioms probeDenBound_sound
#print axioms fiber_support_persists
#print axioms cantorFiber_explicit_proof_tail
#print axioms cantorFiber_boolean_compatible_tail
end
end ATG.GuardedResourcePrograms
