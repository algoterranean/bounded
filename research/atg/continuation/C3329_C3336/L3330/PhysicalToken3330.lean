import PhysicalClock3330
namespace ATG.PAResearch.L3330
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
-- Pair-code transport through an actual unchanged work cell.
theorem pairTransport3330(W a b x:A.α)
    (h0:(M).bit a W↔(M).bit b W)
    (h1:(M).bit (sc M a) W↔(M).bit (sc M b) W)
    (h:pairAtI M W a x):pairAtI M W b x:=by
  rcases h with ⟨he,h0',h1'⟩|⟨he,h0',h1'⟩|⟨he,h0',h1'⟩
  · exact Or.inl ⟨he,fun hb=>h0' (h0.mpr hb),fun hb=>h1' (h1.mpr hb)⟩
  · exact Or.inr (Or.inl ⟨he,fun hb=>h0' (h0.mpr hb),h1.mp h1'⟩)
  · exact Or.inr (Or.inr ⟨he,h0.mp h0',fun hb=>h1' (h1.mpr hb)⟩)

-- The physical A3326 read/low primitive across two adjacent code bits,
-- arbitrary internal head address. Exact selected rows must echo the
-- scanned trit and move right; other tapes/actions not constrained.
include P in
theorem twoReadRight3330(q b n T i r r' E W j old x y:A.α)
    (hj:ltP A j (num M 5))(hs:shapeI2997 M q b n T i W)
    (hs':shapeI2997 M q b n T (sc M i) W)
    (hw:workI M q b n T i r E W)(hw':workI M q b n T (sc M i) r' E W)
    (ho:leP A old T)(hOld:(M).bit (headAtI M q b n T i j old) W)
    (hx:pairAtI M W (cellAtI M q b n T i j old) x)
    (hy:pairAtI M W (cellAtI M q b n T i j (sc M old)) y)
    (hwr:pairAtI M E (actionAtI M q b r j) x)
    (hmv:pairAtI M E (actionAtI M q b r ((M).add (sc M (num M 5)) j)) (num M 2))
    (hwr':pairAtI M E (actionAtI M q b r' j) y)
    (hmv':pairAtI M E (actionAtI M q b r' ((M).add (sc M (num M 5)) j)) (num M 2)):
    leP A (sc M (sc M old)) T∧
    (M).bit (headAtI M q b n T (sc M (sc M i)) j (sc M (sc M old))) W∧
    pairAtI M W (cellAtI M q b n T (sc M i) j (sc M old)) y∧
    ∀p,leP A p T→
       ((M).bit (cellAtI M q b n T i j p) W↔(M).bit (cellAtI M q b n T (sc M (sc M i)) j p) W)∧
       ((M).bit (sc M (cellAtI M q b n T i j p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M (sc M i)) j p)) W):=by
  obtain ⟨hp,hh,hbits⟩:=preserveRight3330 A P q b n T i r E W j old x hj hs hw ho hOld hx hwr hmv
  have hy':pairAtI M W (cellAtI M q b n T (sc M i) j (sc M old)) y:=
    pairTransport3330 A P W _ _ y (hbits _ hp).1 (hbits _ hp).2 hy
  obtain ⟨hp',hh',hbits'⟩:=preserveRight3330 A P q b n T (sc M i) r' E W j (sc M old) y hj hs' hw' hp hh hy' hwr' hmv'
  refine ⟨hp',hh',hy',?_⟩
  intro p h
  exact ⟨(hbits p h).1.trans (hbits' p h).1,(hbits p h).2.trans (hbits' p h).2⟩
#print axioms pairTransport3330
#print axioms twoReadRight3330
end ATG.PAResearch.L3330
