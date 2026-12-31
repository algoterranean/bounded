import CapRow3402
namespace ATG.PAResearch.L3402
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

def StdCandidateWidth3402(raw:List Bool)(q b s:Nat):Prop:=
  ∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
    let r:=stdScan3362 s a w0 w1 w2 w3 w4
    StdPair3362 raw (stdAction3362 q b r 2) (if s=3 ∨ (s=4∧a=3) then 2 else w2)∧
    StdPair3362 raw (stdAction3362 q b r 8) (if s=3 then 2 else 1)

-- Work tape2 at width states: write left marker on start, right
-- marker on measure exit; other actual rows echo. Movement R only
-- on start. No actual tape2 frame or chosen row presumed.
include P in
theorem candidateWidthStep3402(raw:List Bool)(q b s:Nat)(hs:s<q)
    (n T i ip h W F v:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A h T)(hip:leP A ip (sc M n))
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s)) W)
    (hIn:(M).bit (inputAtI M (num M q) (num M b) n T i ip) W)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J h) W)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J h) v)
    (hTable:StdCandidateWidth3402 raw q b s):
    let q':=num M q
    let b':=num M b
    let h':=if s=3 then sc M h else h
    let wr:=if s=3 ∨ (s=4∧ip=sc M n) then num M 2 else v
    (M).bit (headAtI M q' b' n T (sc M i) J h') W∧
    leP A h' T∧pairAtI M W (cellAtI M q' b' n T (sc M i) J h) wr∧
    ∀p,leP A p T→p≠h→
       ((M).bit (cellAtI M q' b' n T i J p) W↔(M).bit (cellAtI M q' b' n T (sc M i) J p) W)∧
       ((M).bit (sc M (cellAtI M q' b' n T i J p)) W↔(M).bit (sc M (cellAtI M q' b' n T (sc M i) J p)) W):=by
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  let S:=num M s
  have hSL:ltP A S q':=numLt3362 A P s q hs
  have hShape:=hTrace.shape i (lt_le A _ _ hi)
  obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
  obtain ⟨p,_,hstU⟩:=hShape.1
  have hsB:leP A S (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hSL) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
  have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hSt).symm
  subst st
  obtain ⟨ip0,hip0,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hSL)
  obtain ⟨p,_,hIpU⟩:=hShape.2.1
  have hIP:ip0=ip:=((hIpU ip0 hip0).mp hib).trans ((hIpU ip hip).mp hIn).symm
  subst ip0
  obtain ⟨old,hold,hOld,hVal⟩:=hread.2.2.1
  obtain ⟨p,_,_,hp⟩:=(hShape.2.2 J (lt_le A _ _ (tapeLt3370 A P 2 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 2 (by decide)))).1
  have he:old=h:=((hp old hold).mp hOld).trans ((hp h ho).mp hHead).symm
  subst old
  obtain ⟨aa,haa,ea⟩:=finiteIndex2973 A P a 3 ha
  obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 hw0
  obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 hw1
  obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 hw2
  obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 hw3
  obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 hw4
  subst a;subst w0;subst w1;subst w2;subst w3;subst w4
  have hV:num M v2=v:=pairUnique3229 A P W _ _ _ hVal hRead
  subst v
  have hEnd:aa=3↔ip=sc M n:=by
    constructor
    · intro he;subst aa
      rcases ha' with ⟨_,hz⟩|⟨hz,_⟩|⟨_,_,_,_,hz|hz⟩
      · change num M 3=num M 0 at hz;exact False.elim (by simpa [numEq3370 A P] using hz)
      · exact hz
      · rw [oneNum3370 A P] at hz;exact False.elim (by simpa [numEq3370 A P] using hz.2)
      · exact False.elim (by simpa [numEq3370 A P] using hz.2)
    · intro he
      subst ip
      exact (numEq3370 A P _ _).mp (inputSymbolUnique3269 A P n (sc M n) (num M aa) (num M 3) F ha' (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  let r:=stdScan3362 s aa v0 v1 v2 v3 v4
  have hScan:scanRowI M S (num M aa) (num M v0) (num M v1) (num M v2) (num M v3) (num M v4)=num M r:=scanNum3362 A P s aa v0 v1 v2 v3 v4
  rw [hScan] at hwork
  obtain ⟨hW,hM⟩:=hTable aa v0 v1 v2 v3 v4 haa hv0 hv1 hv2 hv3 hv4
  let wr:=if s=3 ∨ (s=4∧ip=sc M n) then num M 2 else num M v2
  let mv:=if s=3 then num M 2 else (M).one
  let h':=if s=3 then sc M h else h
  have hwr:pairAtI M e (actionAtI M q' b' (num M r) J) wr:=by
    rw [actionNum3362 A P]
    unfold wr
    by_cases hw:s=3 ∨ (s=4∧ip=sc M n)
    · have hv:s=3 ∨ (s=4∧aa=3):=by simpa only [hEnd] using hw
      simp only [hw,if_true];simp only [hv,if_true] at hW
      exact embeddedPair3362 A P raw _ 2 hW
    · have hv:¬(s=3 ∨ (s=4∧aa=3)):=by simpa only [hEnd] using hw
      simp only [hw,if_false];simp only [hv,if_false] at hW
      exact embeddedPair3362 A P raw _ _ hW
  have hmv:pairAtI M e (actionAtI M q' b' (num M r) ((M).add (sc M (num M 5)) J)) mv:=by
    rw [moveField3370 A P,actionNum3362 A P]
    unfold mv
    by_cases he:s=3
    · simp only [he,if_true] at hM ⊢
      exact embeddedPair3362 A P raw (stdAction3362 q b r (6+2)) 2 (by simpa only [r,he] using hM)
    · simp only [he,if_false] at hM ⊢
      rw [oneNum3370 A P];exact embeddedPair3362 A P raw _ 1 hM
  obtain ⟨new,hn,hNew,hm,hCells⟩:=chosenWork3330 A P q' b' n T i (num M r) e W J h wr mv
    (tapeLt3370 A P 2 (by decide)) hShape hwork ho hHead hwr hmv
  have he:new=h':=by
    apply moveUnique3269 A P _ _ _ _ hm
    unfold h' mv
    by_cases hS:s=3
    · simp only [hS,if_true];exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · simp only [hS,if_false];exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  subst new
  exact ⟨hNew,hn,(hCells h ho).1 rfl,fun p hp hne=>(hCells p hp).2 hne⟩
#print axioms candidateWidthStep3402
end
end ATG.PAResearch.L3402
