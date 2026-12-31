import MeasureFromBlank3386
namespace ATG.PAResearch.L3386
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3338 ATG.PAResearch.L3346 ATG.PAResearch.L3370 ATG.PAResearch.L3362
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 3
local notation "B" => num M 6

def LenBackTable3386(q b e W exit:A.α):Prop:=
  ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
    leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→
    let r:=scanRowI M B a w0 w1 w2 w3 w4
    pairAtI M e (actionAtI M q b r J) w3∧
    (w3≠num M 2→destRel3229 A P q b e W r B∧
        pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) A.zero)∧
    (w3=num M 2→destRel3229 A P q b e W r exit∧
        pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) (M).one)

include P in
theorem lenBackLive3386(q b n T e W F i old v exit:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:LenBackTable3386 A P q b e W exit)
    (hq:ltP A B q)(hi:ltP A i T)(ho:leP A old T)
    (hs:(M).bit (stateAtI M q b n T i B) W)
    (hh:(M).bit (headAtI M q b n T i J old) W)
    (hv:pairAtI M W (cellAtI M q b n T i J old) v):
    ∃r,workI M q b n T i r e W∧pairAtI M e (actionAtI M q b r J) v∧
      (v≠num M 2→pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) A.zero∧
        (M).bit (stateAtI M q b n T (sc M i) B) W)∧
      (v=num M 2→pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) (M).one∧
        (M).bit (stateAtI M q b n T (sc M i) exit) W):=by
  have hShape:=hTrace.shape i (lt_le A _ _ hi)
  obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
  obtain ⟨st0,_,hstU⟩:=hShape.1
  have hsB:leP A B (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
  have he:st=B:=((hstU st hst).mp hstBit).trans ((hstU B hsB).mp hs).symm
  subst st
  obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
  obtain ⟨old',ho',hh',hv'⟩:=hread.2.2.2.1
  obtain ⟨p,_,_,hp⟩:=(hShape.2.2 J (lt_le A _ _ (tapeLt3370 A P 3 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 3 (by decide)))).1
  have hoe:old'=old:=((hp old' ho').mp hh').trans ((hp old ho).mp hh).symm
  subst old'
  have he:w3=v:=pairUnique3229 A P W _ _ _ hv' hv
  subst w3
  let r:=scanRowI M B a w0 w1 w2 v w4
  obtain ⟨hWr,hBack,hExit⟩:=hTable a w0 w1 w2 v w4 ha hw0 hw1 hw2 hw3 hw4
  obtain ⟨st,hst,hstBit,hRank⟩:=hnext
  have hActual:destRel3229 A P q b e W r st:=⟨by rw [←scEq3005 A P];exact hst,
    fun j hj=>hRank j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  have hr:=scanBound3237 A P B q a w0 w1 w2 v w4 hq ha hw0 hw1 hw2 hw3 hw4
  refine ⟨r,hwork,hWr,?_,?_⟩
  · intro hn
    obtain ⟨hd,hm⟩:=hBack hn
    have hEq:=codeDestCopies3237 A P q b e W W r st B hTrace.static hTrace.static hr hActual hd
    exact ⟨hm,hEq ▸ hstBit⟩
  · intro hm
    obtain ⟨hd,hmv⟩:=hExit hm
    have hEq:=codeDestCopies3237 A P q b e W W r st exit hTrace.static hTrace.static hr hActual hd
    exact ⟨hmv,hEq ▸ hstBit⟩

def StdLenBack3386(raw:List Bool)(q b:Nat):Prop:=
  ∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
    let r:=stdScan3362 6 a w0 w1 w2 w3 w4
    StdPair3362 raw (stdAction3362 q b r 3) w3∧
    (w3≠2→beValue (stdDest3362 raw q b r)=6∧StdPair3362 raw (stdAction3362 q b r 9) 0)∧
    (w3=2→beValue (stdDest3362 raw q b r)=8∧StdPair3362 raw (stdAction3362 q b r 9) 1)

include P in
theorem embeddedLenBack3386(raw:List Bool)(W:A.α)(q b:Nat)(hq:8≤q)
    (hRank:RankLocal3229 A P (num M q) (num M b) W)(h:StdLenBack3386 raw q b):
    LenBackTable3386 A P (num M q) (num M b) (embedWord2973 A raw) W (num M 8):=by
  intro a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4
  obtain ⟨aa,haa,ea⟩:=finiteIndex2973 A P a 3 ha
  obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 h0
  obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 h1
  obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 h2
  obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 h3
  obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 h4
  subst a;subst w0;subst w1;subst w2;subst w3;subst w4
  obtain ⟨hWr,hL,hR⟩:=h aa v0 v1 v2 v3 v4 haa hv0 hv1 hv2 hv3 hv4
  dsimp only
  rw [scanNum3362 A P,moveField3370 A P,actionNum3362 A P,actionNum3362 A P]
  refine ⟨embeddedPair3362 A P raw _ _ hWr,?_,?_⟩
  · intro hn
    obtain ⟨hd,hm⟩:=hL (fun he=>hn (congrArg (num M) he))
    exact ⟨embeddedDest3362 A P raw W q b _ 6 (by omega) hRank hd,embeddedPair3362 A P raw _ 0 hm⟩
  · intro he
    obtain ⟨hd,hm⟩:=hR (numInj2981 A P he)
    refine ⟨embeddedDest3362 A P raw W q b _ 8 (by omega) hRank hd,?_⟩
    rw [oneNum3370 A P]
    exact embeddedPair3362 A P raw _ 1 hm
#print axioms lenBackLive3386
#print axioms embeddedLenBack3386
end ATG.PAResearch.L3386
