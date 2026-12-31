import VirtualPA3444
import RebindFrame3455
import AppendRead3451
namespace ATG.PAResearch.Z3499
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3443
open ATG.PAResearch.D3444 ATG.PAResearch.D3364
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3455
open ATG.PAResearch.A3377 ATG.PAResearch.A3409 ATG.PAResearch.A3401 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.TwoSorted PaperI.NativeFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual merged negative child, including the old variable-width raw
-- query and newly appended unit, has exact source virtual read symbol
-- at every internal source head. No fictitious padded query.
include P in
theorem mergedVirtualRead3499(mx K U r a B U0 h:A.α)(side:Nat)
 (hr:leP A r mx)(hcat:MarkedConcat3443 A P K a U B U0)
 (hs:VirtualSide3444 A (A.add K a) h side):
 ∃v:Nat,v<3∧goodSide side v=true∧
   ClearV A P mx K U r a B (num M 1) (A.add (A.succ mx) h)=num M v∧
   inputSymbolI M (A.add K a) h (num M (virtual side v)) U0:=by
 let k:=A.add K a
 have hV(p:A.α):ClearV A P mx K U r a B (num M 1) p=
   CountV A P mx k U0 A.zero r (num M 1) p:=by
   rw [rebindClearCell3455 A P mx K U r a B U0 _ p
     (numeralLt A P 1 2 (by decide)) hr hcat.2.2.1 hcat.2.2.2]
   simp [ReboundV,nOneNe A P,k]
 rcases hs with ⟨rfl,rfl⟩|⟨rfl,hh,hl⟩|⟨rfl,rfl⟩
 · refine ⟨2,by decide,rfl,?_,Or.inl ⟨rfl,rfl⟩⟩
   rw [(C).add0,hV]
   exact countDelimiter3439 A P _ _ _ _ _ hr
 · obtain ⟨j,hj,hjn,_⟩:=queryBackPayload3431 A P mx k U0 h hh hl
   have haddr:A.add (A.succ mx) h=A.add (queryBase3431 A mx) j:=by
     rw [hj,(C).addS,←succ_add A C,←queryBase3431]
   have hv:=countRawPayload3439 A P mx k U0 A.zero r j hr hjn
   rw [haddr,hV]
   by_cases hb:(M).bit j U0
   · refine ⟨1,by decide,rfl,by simpa [hb] using hv,Or.inr (Or.inr ⟨j,lt_le A _ _ hjn,(strictPA3085 A P _ _).mpr hjn,?_,Or.inr ⟨hb,rfl⟩⟩)⟩
     rw [scEq3005 A P];exact hj
   · refine ⟨0,by decide,rfl,by simpa [hb] using hv,Or.inr (Or.inr ⟨j,lt_le A _ _ hjn,(strictPA3085 A P _ _).mpr hjn,?_,Or.inl ⟨hb,?_⟩⟩)⟩
     · rw [scEq3005 A P];exact hj
     · exact zero_add A C _
 · refine ⟨2,by decide,rfl,?_,Or.inr (Or.inl ⟨(scEq3005 A P k).symm,rfl⟩)⟩
   rw [(C).addS,←succ_add A C,←queryBase3431,hV]
   exact countRightDelimiter3439 A P _ _ _ _ _ hr

-- The exact original source movement determines the offset physical
-- query-head movement. The stationary case yields equality of the
-- actual source heads (including clamp at either delimiter).
include P in
theorem mergedVirtualMove3499(mx k h h':A.α)(side act:Nat)(ha:act<3)
 (hs:VirtualSide3444 A k h side)
 (hm:inputMoveI M h h' (num M act) (sc M k)):
 moveI M (A.add (A.succ mx) h) (A.add (A.succ mx) h')
     (num M (if moving3444 side act then act else 1))∧
 (moving3444 side act=false→h=h'):=by
 have hh:=virtualMove3444 A P mx k h h' side act ha hs hm
 refine ⟨hh,?_⟩
 intro hstay
 simp only [hstay,Bool.false_eq_true,if_false] at hh
 have hn:num M 1≠A.zero:=nOneNe A P
 have hne:num M 1≠num M 2:=by intro he;have h:=numInj2981 A P he;omega
 have ho:(M).one=num M 1:=(zero_add A C _).symm
 rcases hh with ⟨he,_⟩|⟨he,hq⟩|⟨he,_⟩
 · exact False.elim (hn he)
 · exact add_cancel_left A C _ _ _ hq
 · exact False.elim (hne he)

#print axioms mergedVirtualRead3499
#print axioms mergedVirtualMove3499
end ATG.PAResearch.Z3499
