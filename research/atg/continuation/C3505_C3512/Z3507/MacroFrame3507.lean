import MacroSyntax3507
import GridReify3507
import RebindFrame3455
namespace ATG.PAResearch.Z3507
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3245
open ATG.PAResearch.D3444 ATG.PAResearch.Z3395 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.D3460
open ATG.PAResearch.A3401 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3377 ATG.PAResearch.A3409
open ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Reconstruct the exact current macro frame from literal packet.
-- The query lane is from the genuine state67 entry, transported via
-- actual packed bit equality; scratch is decoded current physical data.
include P in
theorem macroReify3507(q b n T Z Qw Bw Nw Tw W mx call out cost i row s h K U r a B:A.α)(H0:A.α→A.α)
 (hf0:SFrame A P Qw Bw Nw Tw call (num M 67) (A.succ Nw) W H0 (ClearV A P mx K U r a B))
 (hp:MacroPacket3507 A P q b n T Z Qw Bw Nw Tw W mx call out cost i row s h):
 ∃side:Fin 3,∃V:A.α→A.α→A.α,
   VirtualSide3444 A n h side.val∧
   GridMatches3452 A P q b n T i Z (A.succ i) (V A.zero)∧
   (∀p,V (num M 1) p=ClearV A P mx K U r a B (num M 1) p)∧
   SFrame A P Qw Bw Nw Tw row (coreOrdinal3468 A P q s side.val 1 0) (A.succ Nw) W
     (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V∧
   (M).bit (sOutLen M Qw Bw Nw Tw row out) W:=by
 obtain ⟨_,_,_,_,_,_,_,hg,hQ,_,side,hpose⟩:=hp
 obtain ⟨hv,hhead,hstate,hinput,hh0,hh1,hout⟩:=hpose
 obtain ⟨hgrid,hpairs⟩:=packedGridReify3507 A P q b n T i Z Qw Bw Nw Tw row W (A.succ i) hg
 let V:=fun j p=>if j=A.zero then scratchRead3507 A P Qw Bw Nw Tw row W p else ClearV A P mx K U r a B j p
 have hne:=nOneNe A P
 have he:V A.zero=scratchRead3507 A P Qw Bw Nw Tw row W:=by funext p;simp [V]
 refine ⟨side,V,hv,he.symm ▸ hgrid,fun p=>by simp [V,hne],⟨hstate,hinput,?_⟩,hout⟩
 intro j hj
 rcases finiteTape A P j hj with rfl|rfl
 · exact ⟨by simp [cursorHeads3468,zero_le A C],by simpa [cursorHeads3468] using hh0,
      fun p hp=>by simpa [V] using hpairs p hp⟩
 · refine ⟨by simpa [cursorHeads3468,hne] using hhead,by simpa [cursorHeads3468,hne] using hh1,?_⟩
   intro p hp
   obtain ⟨hH,hL⟩:=hQ p hp
   have hh:= (hf0.2.2 (num M 1) (numeralLt A P 1 2 (by decide))).2.2 p hp
   have hf:pairAtI M W (sCellAt M Qw Bw Nw Tw row (num M 1) p) (ClearV A P mx K U r a B (num M 1) p):=
     (pairTransport3245 A P W W _ _ _ hH hL).mp hh
   simpa [V,hne] using hf

#print axioms macroReify3507
end ATG.PAResearch.Z3507
