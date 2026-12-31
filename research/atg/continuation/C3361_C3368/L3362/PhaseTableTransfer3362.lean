import FiniteCodeTransfer3362
namespace ATG.PAResearch.L3362
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3346 ATG.PAResearch.L3354
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def stdScan3362(s a w0 w1 w2 w3 w4:Nat):Nat:=
  s*972+(3*(3*(3*(3*(3*a+w0)+w1)+w2)+w3)+w4)
include P in
theorem scanNum3362(s a w0 w1 w2 w3 w4:Nat):
    scanRowI M (num M s) (num M a) (num M w0) (num M w1) (num M w2) (num M w3) (num M w4)=
      num M (stdScan3362 s a w0 w1 w2 w3 w4):=by
  unfold scanRowI stdScan3362
  change A.add (A.mul (num M s) (num M 972))
    (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) (A.add (A.mul (num M 3)
      (A.add (A.mul (num M 3) (A.add (A.mul (num M 3) (num M a)) (num M w0))) (num M w1)))
       (num M w2))) (num M w3))) (num M w4))=_
  simp only [←numMul2981 A P,←numAdd2973 A P]

-- Exact standard bit certificates for the two concrete O phase states.
-- These involve only finite raw code bits, not arbitrary PA-model W.
def StdRestore3362(raw:List Bool)(q b:Nat):Prop:=
  ∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
    let r:=stdScan3362 15 a w0 w1 w2 w3 w4
    (w4≠2→beValue (stdDest3362 raw q b r)=15∧
      StdPair3362 raw (stdAction3362 q b r 4) 1∧StdPair3362 raw (stdAction3362 q b r 10) 2)∧
    (w4=2→beValue (stdDest3362 raw q b r)=17∧
      StdPair3362 raw (stdAction3362 q b r 4) 2∧StdPair3362 raw (stdAction3362 q b r 10) 0)
def StdBack3362(raw:List Bool)(q b:Nat):Prop:=
  ∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
    let r:=stdScan3362 17 a w0 w1 w2 w3 w4
    StdPair3362 raw (stdAction3362 q b r 4) w4∧
    (w4≠2→beValue (stdDest3362 raw q b r)=17∧StdPair3362 raw (stdAction3362 q b r 10) 0)∧
    (w4=2→beValue (stdDest3362 raw q b r)=19∧StdPair3362 raw (stdAction3362 q b r 10) 2)

include P in
theorem moveIndex3362:(M).add (sc M (num M 5)) (num M 4)=num M 10:=by
  rw [scEq3005 A P,←numSucc2973 A P]
  change A.add (num M 6) (num M 4)=_
  rw [←numAdd2973 A P]

include P in
theorem embeddedRestore3362(raw:List Bool)(W:A.α)(q b:Nat)(hq:19≤q)
    (hRank:RankLocal3229 A P (num M q) (num M b) W)(h:StdRestore3362 raw q b):
    RestoreTable3346 A P (num M q) (num M b) (embedWord2973 A raw) W:=by
  apply finiteRestore3346 A P
  intro a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4
  obtain ⟨hL,hR⟩:=h a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4
  dsimp only
  rw [scanNum3362 A P,moveIndex3362 A P,actionNum3362 A P,actionNum3362 A P]
  constructor
  · intro hn
    obtain ⟨hd,hw,hm⟩:=hL hn
    refine ⟨embeddedDest3362 A P raw W q b _ 15 (by omega) hRank hd,?_,embeddedPair3362 A P raw _ 2 hm⟩
    rw [show (M).one=num M 1 from (zero_add A C _).symm]
    exact embeddedPair3362 A P raw _ 1 hw
  · intro he
    obtain ⟨hd,hw,hm⟩:=hR he
    exact ⟨embeddedDest3362 A P raw W q b _ 17 (by omega) hRank hd,
       embeddedPair3362 A P raw _ 2 hw,embeddedPair3362 A P raw _ 0 hm⟩

include P in
theorem embeddedBack3362(raw:List Bool)(W:A.α)(q b:Nat)(hq:19≤q)
    (hRank:RankLocal3229 A P (num M q) (num M b) W)(h:StdBack3362 raw q b):
    BackTable3354 A P (num M q) (num M b) (embedWord2973 A raw) W (num M 19):=by
  apply finiteBack3354 A P
  intro a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4
  obtain ⟨hW,hL,hR⟩:=h a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4
  dsimp only
  rw [scanNum3362 A P,moveIndex3362 A P,actionNum3362 A P,actionNum3362 A P]
  refine ⟨embeddedPair3362 A P raw _ w4 hW,?_,?_⟩
  · intro hn
    obtain ⟨hd,hm⟩:=hL hn
    exact ⟨embeddedDest3362 A P raw W q b _ 17 (by omega) hRank hd,embeddedPair3362 A P raw _ 0 hm⟩
  · intro he
    obtain ⟨hd,hm⟩:=hR he
    exact ⟨embeddedDest3362 A P raw W q b _ 19 (by omega) hRank hd,embeddedPair3362 A P raw _ 2 hm⟩

-- Full restore macro now requires only TRUE STANDARD raw bit certificates,
-- not model-specific table or rank-bit hypotheses; rank validity comes
-- from the genuine historical physical prefix record.
include P in
theorem embeddedFullRestore3362(raw:List Bool)(q b:Nat)(hq:19≤q)
    (s n T start W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hForward:StdRestore3362 raw q b)(hBack:StdBack3362 raw q b)
    (hEnd:leP A (A.succ (A.add (A.succ (A.add start s)) s)) T)
    (hSize:leP A (A.succ s) T)
    (hBase:RestoreCore3346 A P A.zero s (num M q) (num M b) n T start W):
    let row:=A.succ (A.add (A.succ (A.add start s)) s)
    (M).bit (stateAtI M (num M q) (num M b) n T row (num M 19)) W∧
    (M).bit (headAtI M (num M q) (num M b) n T row (num M 4) (M).one) W∧
    Restored3354 A P (num M q) (num M b) n T row s W:=by
  have hRankE:Eval M (fun i=>if i=0 then num M q else num M b) (fun _=>W) rankFormula:=by
    have hr:=hTrace.static.1
    rw [renameSformula_eval] at hr
    exact hr
  have hRank:RankLocal3229 A P (num M q) (num M b) W:=(rankExact3229 A P _ _ _).mp hRankE
  exact fullRestore3354 A P s (num M q) (num M b) n T start (embedWord2973 A raw) W F
    hTrace (embeddedRestore3362 A P raw W q b hq hRank hForward)
    (embeddedBack3362 A P raw W q b hq hRank hBack)
    (numLt3362 A P 17 q (by omega)) hEnd hSize hBase
#print axioms scanNum3362
#print axioms moveIndex3362
#print axioms embeddedRestore3362
#print axioms embeddedBack3362
#print axioms embeddedFullRestore3362
end ATG.PAResearch.L3362
