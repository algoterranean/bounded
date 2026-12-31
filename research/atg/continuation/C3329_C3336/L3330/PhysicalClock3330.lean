import WorkUnique3269
namespace ATG.PAResearch.L3330
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Exact selected physical microinstruction in a real packed history:
-- instantiate j=4 for A3326's clock, j=3 for its code scanner.
-- All positions, scan row and words are arbitrary PA-model elements.
include P in
theorem chosenWork3330(q b n T i r E W j old wr mv:A.α)
    (hj:ltP A j (num M 5))(hs:shapeI2997 M q b n T i W)
    (hw:workI M q b n T i r E W)
    (ho:leP A old T)(hOld:(M).bit (headAtI M q b n T i j old) W)
    (hwr:pairAtI M E (actionAtI M q b r j) wr)
    (hmv:pairAtI M E (actionAtI M q b r ((M).add (sc M (num M 5)) j)) mv):
    ∃new,leP A new T∧(M).bit (headAtI M q b n T (sc M i) j new) W∧
      moveI M old new mv∧workUpdateI M q b n T i j old wr W:=by
  have hjl:=lt_le A _ _ hj
  have hjlt:ltI M j (num M 5):=(strictPA3085 A P _ _).mpr hj
  obtain ⟨old',ho',hOld',new,hn,hNew,wr',_,hwr',mv',_,hmv',hm,hu⟩:=hw j hjl hjlt
  obtain ⟨s,_,_,hhead⟩:=(hs.2.2 j hjl hjlt).1
  have he:old'=old:=((hhead old' ho').mp hOld').trans ((hhead old ho).mp hOld).symm
  subst old'
  have hew:wr'=wr:=pairUnique3229 A P E _ wr' wr hwr' hwr
  have hem:mv'=mv:=pairUnique3229 A P E _ mv' mv hmv' hmv
  subst wr';subst mv'
  exact ⟨new,hn,hNew,hm,hu⟩

-- A3326 physical 'clock' state when scanned trit is 0:
-- write zero, move left. The entire selected tape is unchanged,
-- including the scanned cell (which already contained zero).
include P in
theorem blankLeft3330(q b n T i r E W j old pre:A.α)
    (hj:ltP A j (num M 5))(hs:shapeI2997 M q b n T i W)
    (hw:workI M q b n T i r E W)
    (ho:leP A old T)(hOld:(M).bit (headAtI M q b n T i j old) W)
    (hpre:old=sc M pre)
    (hread:pairAtI M W (cellAtI M q b n T i j old) A.zero)
    (hwr:pairAtI M E (actionAtI M q b r j) A.zero)
    (hmv:pairAtI M E (actionAtI M q b r ((M).add (sc M (num M 5)) j)) A.zero):
    leP A pre T∧(M).bit (headAtI M q b n T (sc M i) j pre) W∧
      ∀x,leP A x T→
       ((M).bit (cellAtI M q b n T i j x) W↔(M).bit (cellAtI M q b n T (sc M i) j x) W)∧
       ((M).bit (sc M (cellAtI M q b n T i j x)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) j x)) W):=by
  obtain ⟨new,hn,hNew,hm,hu⟩:=chosenWork3330 A P q b n T i r E W j old A.zero A.zero hj hs hw ho hOld hwr hmv
  have he:new=pre:=moveUnique3269 A P old new pre A.zero hm (Or.inl ⟨rfl,Or.inr hpre⟩)
  subst new
  refine ⟨hn,hNew,?_⟩
  intro x hx
  by_cases h:x=old
  · subst x
    exact pairBits3269 A P W W _ _ A.zero hread ((hu old hx).1 rfl)
  · exact (hu x hx).2 h

-- A3326 physical 'clock' state when scanned trit is 1:
-- consume exactly this one slot by writing zero, move one right.
-- Every other cell retains both raw bits, no later cap slots erased.
include P in
theorem consumeRight3330(q b n T i r E W j old:A.α)
    (hj:ltP A j (num M 5))(hs:shapeI2997 M q b n T i W)
    (hw:workI M q b n T i r E W)
    (ho:leP A old T)(hOld:(M).bit (headAtI M q b n T i j old) W)
    (hwr:pairAtI M E (actionAtI M q b r j) A.zero)
    (hmv:pairAtI M E (actionAtI M q b r ((M).add (sc M (num M 5)) j)) (num M 2)):
    leP A (sc M old) T∧(M).bit (headAtI M q b n T (sc M i) j (sc M old)) W∧
      pairAtI M W (cellAtI M q b n T (sc M i) j old) A.zero∧
      ∀x,leP A x T→x≠old→
       ((M).bit (cellAtI M q b n T i j x) W↔(M).bit (cellAtI M q b n T (sc M i) j x) W)∧
       ((M).bit (sc M (cellAtI M q b n T i j x)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) j x)) W):=by
  obtain ⟨new,hn,hNew,hm,hu⟩:=chosenWork3330 A P q b n T i r E W j old A.zero (num M 2) hj hs hw ho hOld hwr hmv
  have he:new=sc M old:=moveUnique3269 A P old new (sc M old) (num M 2) hm (Or.inr (Or.inr ⟨rfl,rfl⟩))
  subst new
  exact ⟨hn,hNew,(hu old ho).1 rfl,fun x hx he=>(hu x hx).2 he⟩
-- Genuine code-tape read/low or clockback primitive: write the
-- very same trit as read, move one right, preserve all tape cells.
include P in
theorem preserveRight3330(q b n T i r E W j old x:A.α)
    (hj:ltP A j (num M 5))(hs:shapeI2997 M q b n T i W)
    (hw:workI M q b n T i r E W)
    (ho:leP A old T)(hOld:(M).bit (headAtI M q b n T i j old) W)
    (hread:pairAtI M W (cellAtI M q b n T i j old) x)
    (hwr:pairAtI M E (actionAtI M q b r j) x)
    (hmv:pairAtI M E (actionAtI M q b r ((M).add (sc M (num M 5)) j)) (num M 2)):
    leP A (sc M old) T∧(M).bit (headAtI M q b n T (sc M i) j (sc M old)) W∧
      ∀p,leP A p T→
       ((M).bit (cellAtI M q b n T i j p) W↔(M).bit (cellAtI M q b n T (sc M i) j p) W)∧
       ((M).bit (sc M (cellAtI M q b n T i j p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) j p)) W):=by
  obtain ⟨new,hn,hNew,hm,hu⟩:=chosenWork3330 A P q b n T i r E W j old x (num M 2) hj hs hw ho hOld hwr hmv
  have he:new=sc M old:=moveUnique3269 A P old new (sc M old) (num M 2) hm (Or.inr (Or.inr ⟨rfl,rfl⟩))
  subst new
  refine ⟨hn,hNew,?_⟩
  intro p hp
  by_cases he:p=old
  · subst p
    exact pairBits3269 A P W W _ _ x hread ((hu old hp).1 rfl)
  · exact (hu p hp).2 he
#print axioms preserveRight3330
#print axioms chosenWork3330
#print axioms blankLeft3330
#print axioms consumeRight3330
end ATG.PAResearch.L3330
