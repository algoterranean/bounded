import PaperIIAnchorDescentFinal1073
import PaperIConventionalNPComplete

/-! Conventional P != NP rules out a uniform search routine for the
actual raw-word index convention used in the hard anchor. The native
routine is run on the marked index word, so the appropriate compiler
must explicitly mark its marked formula argument and check the supplied
answer directly (not append a spurious second marker). -/
namespace ATG.PaperII.HardConventional1073
open PaperI.Native PCMKernelClosure PCMClocked PCMEnum
open PaperI.RawSearchDecisionCompiler PaperI.StandardClocked PaperI.HardNative
open AnchorNegativeTrace1073 AnchorBadTrace1073
open PNP.Complexity
set_option maxHeartbeats 1500000

def ordinaryFP (w : Word→Word) : Prop := ∃ j,H j=w

def checkMarkedSearch (r : Routine) (F : Word) : Bool :=
  RawParser.verify (mark F) (searchRaw r (mark F))

theorem checkMarkedSearch_rep (r : Routine) : BRep (checkMarkedSearch r) := by
  have hm:=PCMWordCompFull.wordComp (searchRaw r) mark
    (PCMRunSearchFull.runSearch r) PCMMarker.marker_rep
  have hp:=PCMPairFull.pair mark (fun F=>searchRaw r (mark F)) PCMMarker.marker_rep hm
  have h:=PCMBooleanComp.boolComp verifyPair (fun F=>pairRaw (mark F) (searchRaw r (mark F)))
    PCMVerifyFull.verify hp
  have he : (fun F=>verifyPair (pairRaw (mark F) (searchRaw r (mark F))))=checkMarkedSearch r := by
    funext F
    simp [verifyPair,left_pair,right_pair,checkMarkedSearch]
  rw [he] at h
  exact h

theorem checkMarkedSearch_decides (r : Routine)
    (hs : ∀ F : Word,(∃ a : Word,RawParser.verify (mark F) (mark a)=true)→
       checkMarkedSearch r F=true) (F : Word) :
    checkMarkedSearch r F=true↔∃ a : Word,RawParser.verify (mark F) (mark a)=true := by
  constructor
  · intro h
    obtain ⟨a,ha,_⟩:=(RawParser.verify_iff _ _).mp h
    exact ⟨a,by simpa [mark,ha] using h⟩
  · exact hs F

theorem native_marked_search_to_poly_decision (r : Routine)
    (hs:∀ F : Word,(∃ a : Word,RawParser.verify (mark F) (mark a)=true)→checkMarkedSearch r F=true) :
    NativePolySAT := by
  obtain ⟨R,hR⟩:=checkMarkedSearch_rep r
  obtain ⟨E,C,d,hd,hp,hT⟩:=total_decision_of_routine R
  refine ⟨E,C,d,hd,hp,?_⟩
  intro F
  obtain ⟨t,cs,ht,hfirst,hfinal⟩:=hT F
  refine ⟨t,cs,checkMarkedSearch r F,ht,hfirst,?_,checkMarkedSearch_decides r hs F⟩
  rwa [hR F] at hfinal

theorem conventional_no_uniform_raw_search (hne : PneqNP) :
    NoUniformSearch RawParser.verify ordinaryFP := by
  rintro ⟨h,⟨j,rfl⟩,hs⟩
  have hsep:=PaperI.ConventionalSourceMachine.conventional_PneqNP_implies_native_clock_separation hne
  apply hsep
  apply native_polySAT_equiv_clockSAT.mp
  apply native_marked_search_to_poly_decision (routineAt j)
  intro F hpos
  exact hs (mark F) (by obtain ⟨a,ha⟩:=hpos; exact ⟨mark a,ha⟩)

#print axioms checkMarkedSearch_rep
#print axioms checkMarkedSearch_decides
#print axioms native_marked_search_to_poly_decision
#print axioms conventional_no_uniform_raw_search
end ATG.PaperII.HardConventional1073
