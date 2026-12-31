import PaidTimeFunction3590
import ReplyFiber3574
namespace G3510
open G3446 G3478 G3494 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof
open ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVConcreteBridge ATG.TwoSorted ATG.StandardV0
noncomputable section
set_option maxHeartbeats 5000000

def valNum3598:Map 2:=fun _=>z
def valStr3598:Map 2:=fun i=>if i=0 then .var 0 else .var 1
def valAtom3598:OpenFormula 2:=normTester valNum3598 valStr3598 valChallenge
theorem valAtom_standard3598 (F a:Nat):
    standardEval ![a,F] valAtom3598↔actualVal stdCanonical (stdStr F) (stdStr a):=by
  have hu:UOpen standardStructure:=fun p h x=>(standard_open p x).mpr (h x)
  rw [←standard_open,valAtom3598,normTester_exact hu (UOpen_smallFacts hu)]
  · rw [bound_exact standardBridge,valChallenge_exact]
    rfl
  · intro i;exact Or.inl rfl
  · intro i;by_cases h:i=0 <;> simp [valStr3598,h]

theorem paidBaseline_iff3598 (dec:PaidTraceRep3582)(E D F T a:Nat):
    standardEval (fiveEnv3574 E D F T a) (paidBaselineAtom3590 dec)↔
      paidStdCanon3582 dec E D F T a:=by
  constructor
  · exact paidBaseline_standard3590 dec E D F T a
  · intro h
    rw [←standard_open,paidBaselineAtom3590,openSub_exact]
    have he:envSub standardStructure (fiveEnv3574 E D F T a)
      (![z,.var 0,.var 1,.var 2,.var 3,.var 4]:Sub 6 5)=
        deferredEnv3574 E D F T a (0:Nat):=by
      funext j;fin_cases j <;> rfl
    rw [he,paid_atom_exact3582,deferred_atom_exact3574,EmitM3582,standard_value,std_canon3574]
    refine ⟨⟨h.1,?_⟩,?_,h.2.2⟩
    · exact (std_base3574 _ _ _ _ _).mpr h.1.1
    · rw [standard_value,oneCarrier_exact3582];exact h.2.1.symm

theorem paidFiber_standard3598 (dec:PaidTraceRep3582)(E D F T a T' a':Nat)
    (h:paidStdCanon3582 dec E D F T a):
    paidStdCanon3582 dec E D F T' a'↔T'=T∧
      ((a=0∧a'=0)∨(a≠0∧actualVal stdCanonical (stdStr F) (stdStr a'))):=by
  let Z:=evalTerm dec.emit ![E,F,T]
  have fiber:(canonBaseline3574 E D F Z a')↔
    ((a=0∧a'=0)∨(a≠0∧actualVal stdCanonical (stdStr F) (stdStr a'))):=by
    by_cases hf:F=0
    · have ha: a=0 :=(h.1.2.2 hf).2
      constructor
      · intro h';exact Or.inl ⟨ha,(h'.2.2 hf).2⟩
      · rintro (⟨_,rfl⟩|⟨hn,_⟩)
        · rw [←ha];exact h.1
        · exact (hn ha).elim
    · rcases canonical_baseline_signed3574 E D F Z a hf h.1 with hy|hn
      · rw [canonical_yes_fiber3574 E D F Z a Z a' hf h.1 hy.1]
        simp [hy.2.2]
      · rw [canonical_no_fiber3574 E D F Z a Z a' hf h.1 hn.1]
        simp [hn.2]
  constructor
  · intro h'
    have ht:=paid_time_unique3582 dec E D F T' a' T a h' h
    refine ⟨ht,fiber.mp ?_⟩
    simpa only [ht] using h'.1
  · rintro ⟨rfl,h'⟩
    exact ⟨fiber.mpr h',h.2⟩

#print axioms valAtom_standard3598
#print axioms paidBaseline_iff3598
#print axioms paidFiber_standard3598
end
end G3510
