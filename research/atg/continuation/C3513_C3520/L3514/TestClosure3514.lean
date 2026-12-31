import StatusFlag3514
import WidthSegment3514
namespace ATG.PAResearch.L3514
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.PAResearch.L3426 ATG.PAResearch.L3506 ATG.PAResearch.L3434
open Arithmetic (feval teval)
open ATG.PAResearch.L3386 ATG.PAResearch.L3506 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2
local notation "K" => num M 3

def StdTestDest3514(raw:List Bool)(q b:Nat)(states exits:List Nat):Prop:=
 ∀s∈states,∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
  let r:=stdScan3362 s a w0 w1 w2 w3 w4
  ∃d,d∈states++exits∧beValue (stdDest3362 raw q b r)=d∧d≤q+1

def StateIn3514(q b n T row W:A.α)(states:List Nat):Prop:=
 ∃s∈states,(M).bit (stateAtI M q b n T row (num M s)) W

include P in
theorem testNext3514(raw:List Bool)(q b:Nat)(states exits:List Nat)
 (n T i W F:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hStates:∀s∈states,s<q)
 (hSt:StateIn3514 A P (num M q) (num M b) n T i W states)
 (hTable:StdTestDest3514 raw q b states exits):
 StateIn3514 A P (num M q) (num M b) n T (sc M i) W (states++exits):=by
 obtain ⟨s,hs,hState⟩:=hSt
 let q':=num M q
 let b':=num M b
 let e:=embedWord2973 A raw
 let S:=num M s
 have hSL:ltP A S q':=numLt3362 A P s q (hStates s hs)
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
 obtain ⟨p,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hSL) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hState).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hSL)
 obtain ⟨aa,haa,ea⟩:=finiteIndex2973 A P a 3 ha
 obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 hw0
 obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 hw1
 obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 hw2
 obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 hw3
 obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 hw4
 subst a;subst w0;subst w1;subst w2;subst w3;subst w4
 let r:=stdScan3362 s aa v0 v1 v2 v3 v4
 have hScan:scanRowI M S (num M aa) (num M v0) (num M v1) (num M v2) (num M v3) (num M v4)=num M r:=scanNum3362 A P s aa v0 v1 v2 v3 v4
 have hrBound:=scanBound3237 A P S q' (num M aa) (num M v0) (num M v1) (num M v2) (num M v3) (num M v4) hSL ha hw0 hw1 hw2 hw3 hw4
 rw [hScan] at hnext hrBound
 obtain ⟨d,hd,hD,hdb⟩:=hTable s hs aa v0 v1 v2 v3 v4 haa hv0 hv1 hv2 hv3 hv4
 have hRankE:Eval M (fun i=>if i=0 then q' else b') (fun _=>W) rankFormula:=by
  have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
 have hRank:RankLocal3229 A P q' b' W:=(rankExact3229 A P _ _ _).mp hRankE
 obtain ⟨st,hst,hstBit,hBits⟩:=hnext
 have hActual:destRel3229 A P q' b' e W (num M r) st:=⟨by rw [←scEq3005 A P];exact hst,
  fun j hj=>hBits j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
 have hEq:=codeDestCopies3237 A P q' b' e W W (num M r) st (num M d) hTrace.static hTrace.static hrBound hActual
  (embeddedDest3362 A P raw W q b r d hdb hRank hD)
 exact ⟨d,hd,hEq ▸ hstBit⟩

-- Finite disjunction of literal state bits, exact even in nonstandard
-- arithmetic. Empty list formula false = not (0=0).
def stateSetD3514(states:List Nat)(w q b n T row:PATerm):DFormula:=
 match states with
 | []=>.neg (.eq .zero .zero)
 | s::ss=>dor (bitD w (stateT3346 q b n T row (nTerm3101 s))) (stateSetD3514 ss w q b n T row)

theorem stateSetExact3514(ρ:A.Env)(states:List Nat)(w q b n T row:PATerm):
 feval E ρ (stateSetD3514 states w q b n T row)↔
 StateIn3514 A P (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ row) (teval E ρ w) states:=by
 induction states with
 | nil=>simp [stateSetD3514,StateIn3514,Arithmetic.feval]
 | cons s ss ih=>
   unfold stateSetD3514 StateIn3514
   rw [Arithmetic.dor_eval,bitD_internal E H Q,stateTExact3346 A P,nTermEval3101 A P,ih]
   simp only [StateIn3514,List.mem_cons]
   constructor
   · intro hc;rcases hc with h|⟨d,hm,h⟩
     · exact ⟨s,Or.inl rfl,h⟩
     · exact ⟨d,Or.inr hm,h⟩
   · rintro ⟨d,hm,h⟩;rcases hm with he|hm
     · subst d;exact Or.inl h
     · exact Or.inr ⟨d,hm,h⟩

def testD3514(states:List Nat):DFormula:=
 .imp (dle (.var 0) (.var 1))
  (stateSetD3514 states (.var 7) (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)))
def testEnv3514(A:Arithmetic.{0})(L q b n T start W:A.α):A.Env:=
 fun j=>if j=0 then L else if j=1 then q else if j=2 then b else if j=3 then n else
 if j=4 then T else if j=5 then start else W
theorem testExact3514(k L q b n T start W:A.α)(states:List Nat):
 feval E (Arithmetic.push k (testEnv3514 A L q b n T start W)) (testD3514 states)↔
 (leP A k L→StateIn3514 A P q b n T (A.add start k) W states):=by
 unfold testD3514
 change (feval E _ (dle _ _)→feval E _ (stateSetD3514 _ _ _ _ _ _ _))↔_
 rw [Arithmetic.dle_eval E H,stateSetExact3514 A P];rfl

-- Exact path closure up to the first exit. Only absence of exit
-- states is required before the desired endpoint; every intermediate
-- test state is then proved by literal PA induction.
include P in
theorem testSegment3514(raw:List Bool)(q b:Nat)(states exits:List Nat)
 (n T start L W F:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hStates:∀s∈states,s<q)
 (hNoExit:∀k,leP A k L→¬StateIn3514 A P (num M q) (num M b) n T (A.add start k) W exits)
 (hBase:StateIn3514 A P (num M q) (num M b) n T start W states)
 (hTable:StdTestDest3514 raw q b states exits):
 StateIn3514 A P (num M q) (num M b) n T (A.add start L) W states:=by
 let ρ:=testEnv3514 A L (num M q) (num M b) n T start W
 have h0:feval E (Arithmetic.push A.zero ρ) (testD3514 states):=
  (testExact3514 A P _ _ _ _ _ _ _ _ states).mpr (fun _=>by rw [(C).add0];exact hBase)
 have hs(k:A.α)(hPrev:feval E (Arithmetic.push k ρ) (testD3514 states)):
  feval E (Arithmetic.push (A.succ k) ρ) (testD3514 states):=by
   apply (testExact3514 A P _ _ _ _ _ _ _ _ states).mpr;intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨d,hm,hDest⟩:=testNext3514 A P raw q b states exits n T (A.add start k) W F
     hTrace hi hStates ((testExact3514 A P _ _ _ _ _ _ _ _ states).mp hPrev (lt_le A _ _ hlt)) hTable
   rw [shiftedSucc2989 A P start k] at hDest
   rcases List.mem_append.mp hm with h|h
   · exact ⟨d,h,hDest⟩
   · exact False.elim (hNoExit _ hk ⟨d,h,hDest⟩)
 exact (testExact3514 A P _ _ _ _ _ _ _ _ states).mp
  (expanded_induction A C (testD3514 states) ρ h0 hs L) (le_refl A C _)

#print axioms testNext3514
#print axioms stateSetExact3514
#print axioms testExact3514
#print axioms testSegment3514
end ATG.PAResearch.L3514
