import PhysicalClock3330
namespace ATG.PAResearch.L3338
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual selected physical record rows. For integrated O:
-- scanmeta(false) at exhausted separator writes 1, moves right;
-- growsep writes 2 at next blank, moves left;
-- growback writes 1 and moves left over each old slot;
-- fb_restore writes 1 and moves right over each fallback slot.
include P in
theorem overwriteRight3338(q b n T i r E W j old x:A.α)
    (hj:ltP A j (num M 5))(hs:shapeI2997 M q b n T i W)
    (hw:workI M q b n T i r E W)
    (ho:leP A old T)(hOld:(M).bit (headAtI M q b n T i j old) W)
    (hwr:pairAtI M E (actionAtI M q b r j) x)
    (hmv:pairAtI M E (actionAtI M q b r ((M).add (sc M (num M 5)) j)) (num M 2)):
    leP A (sc M old) T∧(M).bit (headAtI M q b n T (sc M i) j (sc M old)) W∧
      pairAtI M W (cellAtI M q b n T (sc M i) j old) x∧
      ∀p,leP A p T→p≠old→
       ((M).bit (cellAtI M q b n T i j p) W↔(M).bit (cellAtI M q b n T (sc M i) j p) W)∧
       ((M).bit (sc M (cellAtI M q b n T i j p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) j p)) W):=by
  obtain ⟨new,hn,hNew,hm,hu⟩:=chosenWork3330 A P q b n T i r E W j old x (num M 2) hj hs hw ho hOld hwr hmv
  have he:new=sc M old:=moveUnique3269 A P old new (sc M old) (num M 2) hm (Or.inr (Or.inr ⟨rfl,rfl⟩))
  subst new
  exact ⟨hn,hNew,(hu old ho).1 rfl,fun p hp hne=>(hu p hp).2 hne⟩

include P in
theorem overwriteLeft3338(q b n T i r E W j old pre x:A.α)
    (hj:ltP A j (num M 5))(hs:shapeI2997 M q b n T i W)
    (hw:workI M q b n T i r E W)
    (ho:leP A old T)(hOld:(M).bit (headAtI M q b n T i j old) W)
    (hpre:old=sc M pre)
    (hwr:pairAtI M E (actionAtI M q b r j) x)
    (hmv:pairAtI M E (actionAtI M q b r ((M).add (sc M (num M 5)) j)) A.zero):
    leP A pre T∧(M).bit (headAtI M q b n T (sc M i) j pre) W∧
      pairAtI M W (cellAtI M q b n T (sc M i) j old) x∧
      ∀p,leP A p T→p≠old→
       ((M).bit (cellAtI M q b n T i j p) W↔(M).bit (cellAtI M q b n T (sc M i) j p) W)∧
       ((M).bit (sc M (cellAtI M q b n T i j p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) j p)) W):=by
  obtain ⟨new,hn,hNew,hm,hu⟩:=chosenWork3330 A P q b n T i r E W j old x A.zero hj hs hw ho hOld hwr hmv
  have he:new=pre:=moveUnique3269 A P old new pre A.zero hm (Or.inl ⟨rfl,Or.inr hpre⟩)
  subst new
  exact ⟨hn,hNew,(hu old ho).1 rfl,fun p hp hne=>(hu p hp).2 hne⟩
-- The actual two selected stage-growth rows move the separator to
-- old+1, replace the old separator by a live stage slot, and preserve
-- every cell outside these two positions. Exact all-model history
-- statement; the fixed O table-to-formula row identification is separate.
include P in
theorem twoMarkerGrowth3338(q b n T i r r' E W j old:A.α)
    (hj:ltP A j (num M 5))
    (hs:shapeI2997 M q b n T i W)(hs':shapeI2997 M q b n T (sc M i) W)
    (hw:workI M q b n T i r E W)(hw':workI M q b n T (sc M i) r' E W)
    (ho:leP A old T)(hOld:(M).bit (headAtI M q b n T i j old) W)
    (hwr:pairAtI M E (actionAtI M q b r j) (M).one)
    (hmv:pairAtI M E (actionAtI M q b r ((M).add (sc M (num M 5)) j)) (num M 2))
    (hwr':pairAtI M E (actionAtI M q b r' j) (num M 2))
    (hmv':pairAtI M E (actionAtI M q b r' ((M).add (sc M (num M 5)) j)) A.zero):
    (M).bit (headAtI M q b n T (sc M (sc M i)) j old) W ∧
    pairAtI M W (cellAtI M q b n T (sc M (sc M i)) j old) (M).one ∧
    pairAtI M W (cellAtI M q b n T (sc M (sc M i)) j (sc M old)) (num M 2) ∧
    ∀p,leP A p T→p≠old→p≠sc M old→
       ((M).bit (cellAtI M q b n T i j p) W↔(M).bit (cellAtI M q b n T (sc M (sc M i)) j p) W)∧
       ((M).bit (sc M (cellAtI M q b n T i j p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M (sc M i)) j p)) W):=by
  obtain ⟨hnew,hhead,hOne,hkeep⟩:=overwriteRight3338 A P q b n T i r E W j old (M).one hj hs hw ho hOld hwr hmv
  obtain ⟨_,hback,hTwo,hkeep'⟩:=overwriteLeft3338 A P q b n T (sc M i) r' E W j (sc M old) old (num M 2)
    hj hs' hw' hnew hhead rfl hwr' hmv'
  have hne:old≠sc M old:=by
    rw [show sc M old=A.succ old from add_one A C old]
    exact ((strictPA3085 A P _ _).mpr (lt_self_succ A C old)).2
  have he:=hkeep' old ho hne
  have hOne':pairAtI M W (cellAtI M q b n T (sc M (sc M i)) j old) (M).one:=by
    unfold pairAtI at hOne ⊢
    rw [←he.1,←he.2]
    exact hOne
  refine ⟨hback,hOne',hTwo,?_⟩
  intro p hp h1 h2
  exact ⟨((hkeep p hp h1).1).trans ((hkeep' p hp h2).1),((hkeep p hp h1).2).trans ((hkeep' p hp h2).2)⟩
#print axioms twoMarkerGrowth3338
#print axioms overwriteRight3338
#print axioms overwriteLeft3338
end ATG.PAResearch.L3338
