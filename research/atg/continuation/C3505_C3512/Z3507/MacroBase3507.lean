import MacroInduct3507
import MacroFrame3507
import InitialLink3468
import TimeoutExact3269
import ClearCells3455
namespace ATG.PAResearch.Z3507
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.L2581 ATG.PAResearch.L3253 ATG.PAResearch.L3269 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.D3460 ATG.PAResearch.D3444
open ATG.PAResearch.A3401 ATG.PAResearch.A3385 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3377 ATG.PAResearch.A3409
open ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3455 ATG.TwoSorted PaperI.NativeFormula PaperI.TerminalFormula PaperI.RankFormula
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Initial macro packet from the actual state67 child call, not an
-- arbitrary semantic source initial object. The genuine firstRecord
-- supplies the actual source initial row. Real 33 physical transitions
-- build exactly the packed grid and keep every old output bit and query.
include P in
theorem macroInit3507(q b E R n Tw e W F mx K U r a B U0 out call T Z cost:A.α)(ans:Bool)
 (ctx:CoreCtx3452 A P q b E R n Tw e W F)
 (hrec:Eval M (stepEnvI M q b (A.add K a) T A.zero A.zero) (stringsI M E Z U0) (firstRecord ans))
 (hpaid:leP A (A.add call (num M 33)) Tw)
 (hr:leP A r mx)(ho:leP A out Tw)
 (hf:ClearFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw call (num M 67) (A.succ n)
   (A.succ mx) mx K U r a B out W):
 MacroExists3507 A P q b (A.add K a) T Z (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw W mx call out cost A.zero:=by
 let Qw:=wrapQ A P q
 let Bw:=(M).length (A.succ Qw)
 let query:=ClearV A P mx K U r a B (num M 1)
 let row:=A.add call (num M 33)
 let V:=initTape3452 A P query 17
 have hne:=nOneNe A P
 have hfull:SFrame A P Qw Bw n Tw call (num M 67) (A.succ n) W (initHead3452 A P (A.succ mx) 0) (initTape3452 A P query 0):=by
   refine ⟨hf.1.1,hf.1.2.1,?_⟩
   intro j hj
   rcases finiteTape A P j hj with rfl|rfl
   · simpa [CountH,initHead3452,initTape3452,ClearV,show num M 0=A.zero from rfl] using hf.1.2.2 A.zero (numeralLt A P 0 2 (by decide))
   · simpa [CountH,initHead3452,initTape3452,query,hne] using hf.1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))
 have hGood:=prefixFromTrace3269 A P q b (A.add K a) T E Z U0 ((firstRecordExact3229 A P q b (A.add K a) T E Z U0 ans).mp hrec).1
 have hinit:=hGood.init
 have hj:=initialExact3029 M q b (A.add K a) T E Z U0
 have hi:inputSymbolI M n (A.succ n) (num M 3) F:=Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩)
 have hip:leP A (A.succ n) (sc M n):=by rw [scEq3005 A P];exact le_refl A C _
 obtain ⟨hf1,ho1,hbits,hgrid⟩:=actualInitialSource3468 A P q b E R n Tw call e W F (A.succ n) (A.succ mx) out (A.add K a) T Z U0
   3 query ctx hpaid (by decide) (clearQueryMarker3455 A P mx K U r a B hr) hfull hip hi ho hf.2 hinit
 have hq:ltP A A.zero q:=by
   obtain ⟨hq,_⟩:=actual_static_dimensions A P q b E Z hGood.static
   exact lt_le_trans A C _ _ _ (succ_pos A C A.zero) hq
 have hcol:leP A (gridEnd3452 A P (A.succ A.zero)) Tw:=by
   have he':gridEnd3452 A P (A.succ A.zero)=num M 16:=by
     unfold gridEnd3452
     rw [(C).mulS,(C).mul0,zero_add A C,←numSucc2973 A P]
   rw [he']
   exact le_trans A C _ _ _ (le_trans A C _ _ _ (numMono2965 A P 16 33 (by decide)) (add_ge_right A C _ _)) hpaid
 have hgrid':GridPacked3507 A P q b (A.add K a) T A.zero Z Qw Bw n Tw row W (A.succ A.zero):=
   frameGridPacked3507 A P q b (A.add K a) T A.zero Z Qw Bw n Tw row W (A.succ A.zero) _ _ _ V hcol (by simpa [numSucc2973 A P 0,show num M 0=A.zero from rfl] using hgrid) hf1
 have hQ:∀p,leP A p Tw→SameCell3460 A P Qw Bw n Tw call row (num M 1) p W:=by
   intro p hp
   have h0:pairAtI M W (sCellAt M Qw Bw n Tw call (num M 1) p) (query p):=
     (hf.1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))).2.2 p hp
   have h1:pairAtI M W (sCellAt M Qw Bw n Tw row (num M 1) p) (query p):=by
     have hh:=(hf1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))).2.2 p hp
     simpa [initTapeQuery3452 A P query 17 (num M 1) p hne] using hh
   exact pairBitsSame3468 A P W _ _ _ h0 h1
 have hpose:MacroPose3507 A P q (A.add K a) Qw Bw n Tw W mx out row A.zero A.zero 0:=by
   have hh0:=hf1.2.2 A.zero (numeralLt A P 0 2 (by decide))
   have hh1:=hf1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))
   refine ⟨Or.inl ⟨rfl,rfl⟩,?_,hf1.1,hf1.2.1,?_,?_,ho1⟩
   · simpa [initHead3452,hne,(C).add0] using hh1.1
   · simpa [initHead3452,show num M 0=A.zero from rfl] using hh0.2.1
   · simpa [initHead3452,hne,(C).add0] using hh1.2.1
 refine ⟨row,A.zero,A.zero,hpaid,add_ge_left A _ _,?_,hq,zero_le A C _,(hj.mp hinit).1,(hj.mp hinit).2.1,hgrid',hQ,hbits,⟨0,hpose⟩⟩
 rw [(C).mul0,(C).add0];exact le_refl A C _

#print axioms macroInit3507
end ATG.PAResearch.Z3507
