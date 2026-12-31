import MeasureEntry3378
namespace ATG.PAResearch.L3378
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
noncomputable section
open Classical
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 3

def StdMeasure3378(raw:List Bool)(q b:Nat):Prop:=
  ∀a w0 w1 w2 w3 w4:Nat,1≤a→a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
  let r:=stdScan3362 4 a w0 w1 w2 w3 w4
  let z:=if a=3 then 6 else 4
  let w:=if a=3 then 2 else 1
  let m:=if a=3 then 0 else 2
  let im:=if a=3 then 1 else 2
  beValue (stdDest3362 raw q b r)=z ∧
  StdPair3362 raw (stdAction3362 q b r 3) w∧
  StdPair3362 raw (stdAction3362 q b r 9) m∧
  StdPair3362 raw (stdAction3362 q b r 5) im

-- All five actual scan trits are allowed. The table has identical
-- physical length-scan action on each body bit, and a marker exit.
include P in
theorem measureLive3378(raw:List Bool)(q b:Nat)(hq:6<q)(n T i k W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(hk:leP A k n)
    (hState:(M).bit (stateAtI M (num M q) (num M b) n T i (num M 4)) W)
    (hInput:(M).bit (inputAtI M (num M q) (num M b) n T i (sc M k)) W)
    (hTable:StdMeasure3378 raw q b):
    let e:=embedWord2973 A raw
    let q':=num M q
    let b':=num M b
    ∃r,workI M q' b' n T i r e W∧nextInputI M q' b' n T i r (sc M k) e W∧
      (if k=n then
        (M).bit (stateAtI M q' b' n T (sc M i) (num M 6)) W∧
        pairAtI M e (actionAtI M q' b' r J) (num M 2)∧
        pairAtI M e (actionAtI M q' b' r ((M).add (sc M (num M 5)) J)) A.zero∧
        pairAtI M e (actionAtI M q' b' r (num M 5)) (M).one
      else
        (M).bit (stateAtI M q' b' n T (sc M i) (num M 4)) W∧
        pairAtI M e (actionAtI M q' b' r J) (M).one∧
        pairAtI M e (actionAtI M q' b' r ((M).add (sc M (num M 5)) J)) (num M 2)∧
        pairAtI M e (actionAtI M q' b' r (num M 5)) (num M 2)):=by
  classical
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  let S:=num M 4
  have hs:ltP A S q':=numLt3362 A P 4 q (by omega)
  have hShape:=hTrace.shape i (lt_le A _ _ hi)
  obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
  obtain ⟨ss,_,hstU⟩:=hShape.1
  have hsb:leP A S (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hs) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
  have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsb).mp hState).symm
  subst st
  obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hs)
  obtain ⟨hh,hhl,hhU⟩:=hShape.2.1
  have hb:leP A (sc M k) (sc M n):=by rw [scEq3005 A P,scEq3005 A P];exact (succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr hk)
  have hipK:ip=sc M k:=((hhU ip hip).mp hib).trans ((hhU (sc M k) hb).mp hInput).symm
  subst ip
  obtain ⟨aa,haa,hea⟩:=finiteIndex2973 A P a 3 ha
  obtain ⟨a0,ha0,he0⟩:=finiteIndex2973 A P w0 2 hw0
  obtain ⟨a1,ha1,he1⟩:=finiteIndex2973 A P w1 2 hw1
  obtain ⟨a2,ha2,he2⟩:=finiteIndex2973 A P w2 2 hw2
  obtain ⟨a3,ha3,he3⟩:=finiteIndex2973 A P w3 2 hw3
  obtain ⟨a4,ha4,he4⟩:=finiteIndex2973 A P w4 2 hw4
  subst a;subst w0;subst w1;subst w2;subst w3;subst w4
  have hNum:1≤aa:=by
    by_contra hn
    have haZ:aa=0:=by omega
    subst aa
    rcases ha' with ⟨hz,_⟩|⟨_,hz⟩|⟨_,_,_,_,hz|hz⟩
    · exact pos_ne_zero A C _ (succ_pos A C _) (by simpa only [scEq3005 A P] using hz)
    · exact (by simpa [numEq3370 A P] using hz)
    · rw [oneNum3370 A P] at hz
      exact (by simpa [numEq3370 A P] using hz.2)
    · exact (by simpa [numEq3370 A P] using hz.2)
  have hEnd:aa=3↔k=n:=by
    constructor
    · intro he
      subst aa
      rcases ha' with ⟨_,hz⟩|⟨hz,_⟩|⟨_,_,_,_,hz|hz⟩
      · change num M 3 = num M 0 at hz; exact False.elim (by simpa [numEq3370 A P] using hz)
      · rw [scEq3005 A P,scEq3005 A P] at hz;exact (C).inj _ _ hz
      · rw [oneNum3370 A P] at hz;exact False.elim (by simpa [numEq3370 A P] using hz.2)
      · exact False.elim (by simpa [numEq3370 A P] using hz.2)
    · intro he
      subst k
      have hA:=inputSymbolUnique3269 A P n (sc M n) (num M aa) (num M 3) F ha' (Or.inr (Or.inl ⟨rfl,rfl⟩))
      exact (numEq3370 A P _ _).mp hA
  let r:=stdScan3362 4 aa a0 a1 a2 a3 a4
  have hRB:=scanBound3237 A P S q' (num M aa) (num M a0) (num M a1) (num M a2) (num M a3) (num M a4) hs ha hw0 hw1 hw2 hw3 hw4
  have hScan:scanRowI M S (num M aa) (num M a0) (num M a1) (num M a2) (num M a3) (num M a4)=num M r:=scanNum3362 A P 4 aa a0 a1 a2 a3 a4
  rw [hScan] at hRB hwork hni hnext
  obtain ⟨hd,hw,hm,him⟩:=hTable aa a0 a1 a2 a3 a4 hNum haa ha0 ha1 ha2 ha3 ha4
  have hRankE:Eval M (fun i=>if i=0 then q' else b') (fun _=>W) rankFormula:=by
    have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
  have hRank:RankLocal3229 A P q' b' W:=(rankExact3229 A P _ _ _).mp hRankE
  obtain ⟨st,hsB,hstBit,hBits⟩:=hnext
  have hActual:destRel3229 A P q' b' e W (num M r) st:=⟨by rw [←scEq3005 A P];exact hsB,
    fun j hj=>hBits j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  refine ⟨num M r,hwork,hni,?_⟩
  by_cases hn:k=n
  · have haE:=hEnd.mpr hn
    simp only [hn,if_true]
    simp only [haE,if_true] at hd hw hm him
    have hE:=codeDestCopies3237 A P q' b' e W W (num M r) st (num M 6) hTrace.static hTrace.static hRB hActual
      (embeddedDest3362 A P raw W q b r 6 (by omega) hRank (by simpa only [r,haE] using hd))
    refine ⟨hE ▸ hstBit,?_,?_,?_⟩
    · rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ (by simpa only [r,haE] using hw)
    · rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw (stdAction3362 q b r (6+3)) 0 (by simpa only [r,haE] using hm)
    · rw [actionNum3362 A P,oneNum3370 A P];exact embeddedPair3362 A P raw _ _ (by simpa only [r,haE] using him)
  · have haE:aa≠3:=fun he=>hn (hEnd.mp he)
    simp only [hn,if_false]
    simp only [haE,if_false] at hd hw hm him
    have hE:=codeDestCopies3237 A P q' b' e W W (num M r) st (num M 4) hTrace.static hTrace.static hRB hActual
      (embeddedDest3362 A P raw W q b r 4 (by omega) hRank hd)
    refine ⟨hE ▸ hstBit,?_,?_,?_⟩
    · rw [actionNum3362 A P,oneNum3370 A P];exact embeddedPair3362 A P raw _ _ hw
    · rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hm
    · rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ him
#print axioms measureLive3378
end
end ATG.PAResearch.L3378
