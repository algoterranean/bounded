import PaidTest3530
namespace ATG.PAResearch.L3538
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
open ATG.PAResearch.L3410 ATG.PAResearch.L3418 ATG.PAResearch.L3434 ATG.PAResearch.L3426 ATG.PAResearch.L3506
local notation "K" => num M 2


-- The actual scan trit of any of the fixed five work tapes.
def scanTrit3538(j w0 w1 w2 w3 w4:Nat):Nat:=
 if j=0 then w0 else if j=1 then w1 else if j=2 then w2 else if j=3 then w3 else w4
def StdQuietTape3538(raw:List Bool)(q b s j:Nat)(stay:Bool):Prop:=
 ∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
 let r:=stdScan3362 s a w0 w1 w2 w3 w4
 StdPair3362 raw (stdAction3362 q b r j) (scanTrit3538 j w0 w1 w2 w3 w4)∧
 (stay=true→StdPair3362 raw (stdAction3362 q b r (6+j)) 1)

def QuietCells3538(q b n T i row W j:A.α):Prop:=
 ∀p,leP A p T→
 ((M).bit (cellAtI M q b n T i j p) W↔(M).bit (cellAtI M q b n T row j p) W)∧
 ((M).bit (sc M (cellAtI M q b n T i j p)) W↔(M).bit (sc M (cellAtI M q b n T row j p)) W)

-- Arbitrary physical tape: exact write echo and optional stationary
-- head, selecting the literal historical row from actual trace.
include P in
theorem quietTapeRow3538(raw:List Bool)(q b s j:Nat)(stay:Bool)(hs:s<q)(hj:j<5)
 (n T i W F h:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(ho:leP A h T)
 (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s)) W)
 (hHead:stay=true→(M).bit (headAtI M (num M q) (num M b) n T i (num M j) h) W)
 (hTable:StdQuietTape3538 raw q b s j stay):
 QuietCells3538 A P (num M q) (num M b) n T i (sc M i) W (num M j)∧
 (stay=true→(M).bit (headAtI M (num M q) (num M b) n T (sc M i) (num M j) h) W):=by
 let q':=num M q
 let b':=num M b
 let e:=embedWord2973 A raw
 let S:=num M s
 let J:=num M j
 have hSL:ltP A S q':=numLt3362 A P s q hs
 have hJ:=tapeLt3370 A P j hj
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
 obtain ⟨p,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hSL) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hSt).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hSL)
 obtain ⟨aa,haa,ea⟩:=finiteIndex2973 A P a 3 ha
 obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 hw0
 obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 hw1
 obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 hw2
 obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 hw3
 obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 hw4
 subst a;subst w0;subst w1;subst w2;subst w3;subst w4
 let tr:=scanTrit3538 j v0 v1 v2 v3 v4
 have hRead:readI M q' b' n T i J (num M tr) W:=by
  have hCases:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
  rcases hCases with h0|h1|h2|h3|h4
  · subst j;exact hread.1
  · subst j;exact hread.2.1
  · subst j;exact hread.2.2.1
  · subst j;exact hread.2.2.2.1
  · subst j;exact hread.2.2.2.2
 obtain ⟨old,hold,hOld,hVal⟩:=hRead
 let r:=stdScan3362 s aa v0 v1 v2 v3 v4
 have hScan:scanRowI M S (num M aa) (num M v0) (num M v1) (num M v2) (num M v3) (num M v4)=num M r:=scanNum3362 A P s aa v0 v1 v2 v3 v4
 rw [hScan] at hwork
 obtain ⟨hW,hM⟩:=hTable aa v0 v1 v2 v3 v4 haa hv0 hv1 hv2 hv3 hv4
 have hwr:pairAtI M e (actionAtI M q' b' (num M r) J) (num M tr):=by
  dsimp [J];rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hW
 obtain ⟨old',hold',hOld',new,_,hNew,wr,_,hWr,mv,_,hMv,hMove,hCells⟩:=hwork J (lt_le A _ _ hJ) ((strictPA3085 A P _ _).mpr hJ)
 obtain ⟨p,_,_,hu⟩:=(hShape.2.2 J (lt_le A _ _ hJ) ((strictPA3085 A P _ _).mpr hJ)).1
 have he:old'=old:=((hu old' hold').mp hOld').trans ((hu old hold).mp hOld).symm
 subst old'
 have he:wr=num M tr:=pairUnique3229 A P e _ _ _ hWr hwr
 subst wr
 refine ⟨fun p hp=>?_,fun hStay=>?_⟩
 · by_cases he:p=old
   · subst p;exact pairBits3269 A P W W _ _ (num M tr) hVal ((hCells old hold).1 rfl)
   · exact (hCells p hp).2 he
 · have hm:pairAtI M e (actionAtI M q' b' (num M r) ((M).add (sc M (num M 5)) J)) (num M 1):=by
    dsimp [J];rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ (hM hStay)
   have hmEq:mv=num M 1:=pairUnique3229 A P e _ _ _ hMv hm
   subst mv
   have he:new=old:=moveUnique3269 A P _ _ _ _ hMove (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
   subst new
   have he:old=h:=((hu old hold).mp hOld).trans ((hu h ho).mp (hHead hStay)).symm
   simpa only [he] using hNew

#print axioms quietTapeRow3538
end ATG.PAResearch.L3538
