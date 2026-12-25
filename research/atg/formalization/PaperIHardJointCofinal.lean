import PaperIHardJointConcrete
import PaperIHardCofinalAppointments

/-! Same actual hard seed, selected boundary, represented through-zero
and arbitrary successor closure, and genuine raw SAT compiler. The only
remaining mathematical premise here is the finite simultaneous hard
omission hypothesis, not any trace construction or appointment axiom. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.PaperII
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.CoordinateResourcePrograms (getS)
open PaperI.Native PaperI.NativeFormula PaperI.TerminalAmbient PaperI.OrdinaryVerifier
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_hard_joint_cofinal (H : Nat→Nat) (host : HardPoint→Nat) (hf : HardFinite H host) :
    ∃ x : Nat→HardPoint,∃ ts : Nat→List Nat,
      (∀ i,i≤(x i).t) ∧ (∀ i,(ts i).length=i) ∧
      (∀ i j,(ts i).getD j 0≤(x i).time) ∧
      let G:=hardAdviceSeed 1 H host (fun x=>joined x.layout) HardPoint.metadata x ts
      PathOmission G (fun i=>(x i).layout) ∧
      (∀ ν s,¬Holds (hull G) ν s OrdinaryUDecFormula ∧ ¬Holds (hull G) ν s OrdinaryTDecFormula) ∧
      (∀ d≥2,∀ ν s,¬Holds (hull G) ν s (LowerExpanded d)) := by
  obtain ⟨x,ts,hx,hlen,hb,ho,hlower,hsel,hmiss⟩:=hard_seed_actual_appointments_cofinal H host hf
  let G:=hardAdviceSeed 1 H host (fun x=>joined x.layout) HardPoint.metadata x ts
  let q:AProgram:=.advice 7
  let b:AProgram:=.advice 8
  let n:AProgram:=.add (.advice 2) .one
  let E:=codeProg
  let F:=hardLongProg (.advice 2)
  let C:=hardPrefixFamily G q b n E F
  let T:=namedNum G (.advice 6)
  have hmeta (i j : Nat) (hj:j<9) :
      nr G (.advice j) i=((x i).metadata).getD j 0 :=
    reserved_named_metadata 1 H host (fun x=>joined x.layout) HardPoint.metadata 9 x ts (fun _=>rfl) hj i
  have hcode : ∀ i,sr G E i=marked (x i).layout := by
    intro i
    change getS (runA 1 H (host (x i)) (joined (x i).layout) (G.advice i) codeProg)=_
    exact codeProg_exact _ _ _ _ _ (hmeta i 0 (by decide))
  have hfits : ∀ᶠ i in (U : Filter Nat),Fits (x i).layout :=
    Filter.Eventually.of_forall fun i=>hardPoint_fits (x i)
  have hm : ∀ᶠ i in (U : Filter Nat),nr G q i=(x i).layout.q∧nr G b i=width (x i).layout.q∧
      nr G n i=(x i).layout.h+1∧sr G E i=marked (x i).layout∧sr G F i=mark (hardLongInput (x i).layout.h) := by
    apply Filter.Eventually.of_forall
    intro i
    refine ⟨hmeta i 7 (by decide),hmeta i 8 (by decide),?_,hcode i,?_⟩
    · change nr G (.advice 2) i+1=_
      rw [show nr G (.advice 2) i=(x i).layout.h from hmeta i 2 (by decide)]
    · unfold F
      rw [longProg_run,show nr G (.advice 2) i=(x i).layout.h from hmeta i 2 (by decide)]
  have hzero : hardRepresentedPrefix G q b n E F (hull G).zero := by
    apply hard_zero_represented G (fun i=>(x i).layout) (fun i=>hardLongInput (x i).layout.h) q b n E F hfits
    exact hm.mono fun i hi=>⟨hi.1,hi.2.1,by simpa [hardLongInput] using hi.2.2.1,hi.2.2.2⟩
  have hext : ∀ j,hardRepresentedPrefix G q b n E F j→hardRepresentedPrefix G q b n E F ((hull G).add j (hull G).one) :=
    hard_successor_represented G (fun i=>(x i).layout) q b n E F hfits hm
  refine ⟨x,ts,hx,hlen,hb,ho,?_,hlower⟩
  intro ν s
  apply reserved_refute_ordinary G C T
    (fun j _=>(hardPrefixFamily_correct G q b n E F j).1)
    ((hardPrefixFamily_correct G q b n E F _).2.mpr hzero) hmiss _ hsel ν s
  intro j _ hSat
  exact (hardPrefixFamily_correct G q b n E F _).2.mpr
    (hext j ((hardPrefixFamily_correct G q b n E F _).2.mp hSat))

#print axioms actual_hard_joint_cofinal
end
end PaperI.HardNative
