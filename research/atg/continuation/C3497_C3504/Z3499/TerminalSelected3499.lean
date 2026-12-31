import TerminalPhysical3499
import LastSelected3499
import ArrivalSide3499
namespace ATG.PAResearch.Z3499
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.PAResearch.D3444 ATG.PAResearch.D3364 ATG.PAResearch.D3452 ATG.PAResearch.D3468
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3443 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 18000000
set_option maxRecDepth 22000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def recordSign3499(ans:Bool):Fin 2:=if ans then 0 else 1

-- From the actual terminal predecessor and the literal selected
-- original row, execute the genuine terminal dispatcher at phase26.
-- The source record may have a different rank-prefix word Z, but
-- lastSelected3499 proves the destination in the actual E/R static table.
-- The exact query head movement is derived from that record, not chosen
-- independently. No requirement that the source stops on a delimiter.
include P in
theorem terminalSelected3499(q b E R n T i e W F mx K U r len B U0 out
    srcT srcI Z s h sa w0 w1 w2 w3 w4:A.α)(side:Fin 3)(ans:Bool)
 (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E R n T e W F)
 (hpaid:ltP A (A.succ i) T)
 (hrec:Eval M (stepEnvI M q b (A.add K len) srcT A.zero A.zero) (stringsI M E Z U0) (firstRecord ans))
 (hpred:srcT=A.succ srcI)(hs:ltP A s q)(hsb:(M).bit (stateAtI M q b (A.add K len) srcT srcI s) Z)
 (hh:leP A h (sc M (A.add K len)))(hhb:(M).bit (inputAtI M q b (A.add K len) srcT srcI h) Z)
 (hsa:inputSymbolI M (A.add K len) h sa U0)
 (hr0:readI M q b (A.add K len) srcT srcI (num M 0) w0 Z)
 (hr1:readI M q b (A.add K len) srcT srcI (num M 1) w1 Z)
 (hr2:readI M q b (A.add K len) srcT srcI (num M 2) w2 Z)
 (hr3:readI M q b (A.add K len) srcT srcI (num M 3) w3 Z)
 (hr4:readI M q b (A.add K len) srcT srcI (num M 4) w4 Z)
 (hrid:ltP A (scanRowI M s sa w0 w1 w2 w3 w4) (A.mul (num M 972) q))
 (hside:VirtualSide3444 A (A.add K len) h side.val)
 (hr:leP A r mx)(hcat:MarkedConcat3443 A P K len U B U0)
 (hV:∀p,V (num M 1) p=ClearV A P mx K U r len B (num M 1) p)
 (hW:V (num M 0) A.zero=num M 2)
 (hf:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i
    (coreOrdinal3468 A P q (scanRowI M s sa w0 w1 w2 w3 w4) side.val 26 0)
    (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V)
 (hout:leP A out T)(hhot:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i out) W):
 let q':=wrapQ A P q
 let b':=(M).length (A.succ q')
 ∃row h', ∃side':Fin 3, ∃v':Nat,
   (row=A.succ i∨row=A.succ (A.succ i)) ∧
   leP A h' (sc M (A.add K len)) ∧ (M).bit (inputAtI M q b (A.add K len) srcT srcT h') Z∧
   VirtualSide3444 A (A.add K len) h' side'.val∧ v'<3∧goodSide side'.val v'=true∧
   V (num M 1) (A.add (A.succ mx) h')=num M v'∧
   SFrame A P q' b' n T row
     (A.add (num M 67) (clearFindOrd3499 A P q side'.val (recordSign3499 ans).val))
     (A.succ n) W (cursorHeads3468 A (A.succ A.zero) (A.add (A.succ mx) h')) V∧
   (M).bit (sOutLen M q' b' n T row out) W∧
   (∀j,ltP A j out→((M).bit (sOutBit M q' b' n T i j) W↔(M).bit (sOutBit M q' b' n T row j) W)):=by
 let k:=A.add K len
 let rid:=scanRowI M s sa w0 w1 w2 w3 w4
 let sg:=recordSign3499 ans
 let H:=A.add (A.succ mx) h
 obtain ⟨v,hv,hgood,hread,hvirt⟩:=mergedVirtualRead3499 A P mx K U r len B U0 h side.val hr hcat hside
 have hreadV:V (num M 1) H=num M v:=(hV H).trans hread
 obtain ⟨hd,mv,hm,hact,h',hh',hhb',hmove⟩:=lastSelected3499 A P q b k srcT E R Z U0 srcI s h sa w0 w1 w2 w3 w4 ans
   ctx.source hrec hpred hs hsb hh hhb hsa hr0 hr1 hr2 hr3 hr4
 have hdest:destRel3229 A P q b E R rid (termDest3499 A q sg.val):=by
   cases ans <;> exact hd
 have ht:ltP A i T:=lt_trans A C _ _ _ (lt_self_succ A C i) hpaid
 have hip:leP A (A.succ n) (sc M n):=by rw [scEq3005 A P];exact le_refl A C _
 have hinput:inputSymbolI M n (A.succ n) (num M 3) F:=Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩)
 obtain ⟨hphysical,hstayEq⟩:=mergedVirtualMove3499 A P mx k h h' side.val mv hm hside hmove
 by_cases hmoving:moving3499 side.val mv=true
 · have hmv:mv=0∨mv=2:=by
     have hne:mv≠1:=by intro he;subst mv;simp [moving3499] at hmoving
     omega
   obtain ⟨m:Fin 2,hmv'⟩:∃m:Fin 2,mv=2*m.val:=by
     rcases hmv with rfl|rfl
     · exact ⟨0,rfl⟩
     · exact ⟨1,rfl⟩
   subst mv
   have hmphys:moveI M H (A.add (A.succ mx) h') (num M (2*m.val)):=by
     change moveI M H (A.add (A.succ mx) h') (num M (if moving3499 side.val (2*m.val) then 2*m.val else 1)) at hphysical
     simpa only [hmoving,if_true] using hphysical
   obtain ⟨harr,hout1,hkeep1⟩:=terminalMoving3499 A P q b E R n T i e W F (A.succ n) H
     (A.add (A.succ mx) h') out rid side sg m 3 v V ctx ht hrid (by decide) hv hgood hmoving
     hdest hact hmphys hf hip hinput hW hreadV hout hhot
   let sideN:=virtualSide3444 A k h'
   have hsideN:VirtualSide3444 A k h' sideN:=virtualSideExact3444 A P k h' (by simpa [scEq3005 A P] using hh')
   obtain ⟨v',hv',hgood',hread',_⟩:=mergedVirtualRead3499 A P mx K U r len B U0 h' sideN hr hcat hsideN
   have hsideeq:arrivalSide3499 (2*m.val) v'=sideN:=arrivalSideExact3499 A P k h h' m side.val sideN v' hside hsideN hgood' hmoving hmove
   have hbound:sideN<3:=by rcases hsideN with ⟨he,_⟩|⟨he,_,_⟩|⟨he,_⟩ <;> omega
   have hreadV':V (num M 1) (A.add (A.succ mx) h')=num M v':=(hV _).trans hread'
   obtain ⟨hclean,hout2,hkeep2⟩:=terminalArrival3499 A P q b E R n T (sc M i) e W F (A.succ n)
     (A.add (A.succ mx) h') out m sg 3 v' V ctx (by simpa [scEq3005 A P] using hpaid) (by decide) hv'
     harr hip hinput hW hreadV' hout hout1
   rw [hsideeq] at hclean
   simp only [scEq3005 A P] at hclean hout2
   refine ⟨_,h',⟨sideN,hbound⟩,v',Or.inr rfl,hh',hhb',hsideN,hv',hgood',hreadV',hclean,hout2,?_⟩
   intro j hj
   have hn:sc M (sc M i)=A.succ (A.succ i):=by rw [scEq3005 A P,scEq3005 A P]
   rw [←hn]
   exact (hkeep1 j hj).trans (hkeep2 j hj)
 · have hfmove:moving3499 side.val mv=false:=Bool.eq_false_iff.mpr hmoving
   have he:h=h':=hstayEq hfmove
   subst h'
   obtain ⟨hclean,hout1,hkeep⟩:=terminalDirect3499 A P q b E R n T i e W F (A.succ n) H out rid side sg 3 mv v V ctx ht
     hrid (by decide) hv hm hgood hfmove hdest hact hf hip hinput hW hreadV hout hhot
   rw [scEq3005 A P] at hclean hout1 hkeep
   exact ⟨_,h,side,v,Or.inl rfl,hh',hhb',hside,hv,hgood,hreadV,hclean,hout1,hkeep⟩

#print axioms terminalSelected3499
end ATG.PAResearch.Z3499
