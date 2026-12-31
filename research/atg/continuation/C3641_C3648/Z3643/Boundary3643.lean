import ClockAdvance3643
import SourceSelect3627
import SourceOutFrame3627
import SourceNextFrame3627
namespace ATG.PAResearch.Z3643
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603 ATG.PAResearch.Z3611 ATG.PAResearch.Z3619 ATG.PAResearch.Z3627 ATG.PAResearch.Z3635
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 1600000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
-- START-frame after i original source steps, with actual common
-- history W and original historical source history J. H,V are
-- reification conveniences; literal induction will quantify only
-- original numeric frame coordinates.
structure MacroBoundary3643(q b n U i e J T t W N ip old base cap x L p:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α):Prop where
  physical:Frame3378 A P (num M 2202) (num M 12) n T t (num M 182) ip W H V
  source:SFrame A P q b n U i N ip J H V
  output:SourceOutMap3627 A P q b n U i old J V
  hip:leP A ip (sc M n)
  live:ltP A N q
  head2:H (num M 2)=A.succ old
  head3:H (num M 3)=A.zero
  head4:H (num M 4)=A.succ (A.add base cap)
  code:PhysicalExpandedBits3587 A P V L p
  marker:V (num M 3) A.zero=num M 2
  right:V (num M 3) (A.succ L)=num M 2
  clock:ClockImage3643 A P V base cap i x
  unary:∀h,ltP A (A.succ (A.add base cap)) h→leP A h (A.add (A.succ (A.add base cap)) N)→V (num M 4) h=num M 1
  tail:∀h,ltP A (A.add (A.succ (A.add base cap)) N) h→V (num M 4) h=A.zero

include P in
theorem sourceScanStandard3643(q b n U i N ip J F:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α)
 (hSrc:SFrame A P q b n U i N ip J H V)(hShape:sShape M q b n U i J)(hip:leP A ip (sc M n)):
 ∃a w0 w1:Nat,a≤3∧w0≤2∧w1≤2∧inputSymbolI M n ip (num M a) F∧
 V (num M 0) (H (num M 0))=num M w0∧V (num M 1) (H (num M 1))=num M w1:=by
 obtain ⟨a,ha,hA⟩:=inputSymbolTotal3237 A P n ip F (by simpa [scEq3005 A P] using hip)
 obtain ⟨an,han,he⟩:=finiteIndex2973 A P a 3 ha
 subst a
 have hj0:=numLt3362 A P 0 2 (by decide)
 have hj1:=numLt3362 A P 1 2 (by decide)
 obtain ⟨h0,_,h0cells⟩:=hSrc.2.2 (num M 0) hj0
 obtain ⟨h1,_,h1cells⟩:=hSrc.2.2 (num M 1) hj1
 obtain ⟨w0,hw0,hW0⟩:=(hShape.2.2.1 (num M 0) (lt_le A _ _ hj0) ((strictPA3085 A P _ _).mpr hj0)).2 _ h0
 obtain ⟨w1,hw1,hW1⟩:=(hShape.2.2.1 (num M 1) (lt_le A _ _ hj1) ((strictPA3085 A P _ _).mpr hj1)).2 _ h1
 obtain ⟨v0,hv0,he0⟩:=finiteIndex2973 A P w0 2 hw0
 obtain ⟨v1,hv1,he1⟩:=finiteIndex2973 A P w1 2 hw1
 subst w0;subst w1
 exact ⟨an,v0,v1,han,hv0,hv1,hA,
  pairUnique3229 A P J _ _ _ (h0cells _ h0) hW0,
  pairUnique3229 A P J _ _ _ (h1cells _ h1) hW1⟩
#print axioms sourceScanStandard3643
end ATG.PAResearch.Z3643
