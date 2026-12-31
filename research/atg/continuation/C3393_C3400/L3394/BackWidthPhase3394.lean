import BackWidthSyntax3394
import LenBackInput3394
namespace ATG.PAResearch.L3394
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3338 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3370 ATG.PAResearch.L3330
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

-- Any row that echoes the scanned trit and preserves every other cell
-- preserves the entire already-restored stage tape.
include P in
theorem restoredTransport3394(q b n T row s W:A.α)
    (hpast:Measured3394 A P q b n T row s W)
    (hSize:leP A (A.succ s) T)
    (hkeep:∀p,leP A p T→
      ((M).bit (cellAtI M q b n T row J p) W↔(M).bit (cellAtI M q b n T (sc M row) J p) W)∧
      ((M).bit (sc M (cellAtI M q b n T row J p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M row) J p)) W)):
    Measured3394 A P q b n T (sc M row) s W:=by
  obtain ⟨hAll,hL,hR⟩:=hpast
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have hb:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C s)) hSize)
    have hBits:=hkeep (A.succ p) hb
    obtain ⟨h0,h1⟩:=hAll p hp
    exact ⟨fun hx=>h0 (hBits.1.mpr hx),hBits.2.mp h1⟩
  · have hb:=hkeep A.zero (zero_le A C _)
    exact ⟨hb.1.mp hL.1,fun hx=>hL.2 (hb.2.mpr hx)⟩
  · have hb:=hkeep (A.succ s) hSize
    exact ⟨hb.1.mp hR.1,fun hx=>hR.2 (hb.2.mpr hx)⟩

include P in
theorem backAdvance3394(k s q b n T start e W F exit:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:LenBackTable3386 A P q b e W exit)
    (hStay:InputStayTable3394 A P q b e)
    (hq:ltP A B q)(hk:ltP A k s)(hi:ltP A (A.add start k) T)
    (hSize:leP A (A.succ s) T)
    (h:BackWidthCore3394 A P k s q b n T start W):
    BackWidthCore3394 A P (A.succ k) s q b n T start W:=by
  obtain ⟨old,hold,hst,hin,hh,hp⟩:=h
  obtain ⟨p,hpEq⟩:=hk
  have he:old=A.succ p:=add_cancel_left A C _ _ k (hold.trans hpEq.symm)
  subst old
  let row:=A.add start k
  have hpS:leP A (A.succ p) s:=by rw [←hold];exact add_ge_right A C _ _
  have hpl:ltP A p s:=(succ_le_lt A C _ _).mp hpS
  have ho:leP A (A.succ p) T:=le_trans A C _ _ _ hpS (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C s)) hSize)
  have hBits:=hp.1 p hpl
  have hIn':(M).bit (inputAtI M q b n T row (sc M n)) W:=by rw [scEq3005 A P];exact hin
  have hOne:pairAtI M W (cellAtI M q b n T row J (A.succ p)) (M).one:=Or.inr (Or.inl ⟨rfl,hBits.1,hBits.2⟩)
  obtain ⟨r,hw,hInNext,hwr,hBack,_⟩:=lenBackInputLive3394 A P q b n T e W F row (A.succ p) (M).one exit hTrace hTable hStay hq hi ho hst hIn' hh hOne
  obtain ⟨hmv,hst'⟩:=hBack (digitSeparation3269 A P).2.2
  obtain ⟨_,hHead,hWrite,hKeep⟩:=overwriteLeft3338 A P q b n T row r e W J (A.succ p) p (M).one
    (tapeLt3370 A P 3 (by decide)) (hTrace.shape row (lt_le A _ _ hi)) hw ho hh (scEq3005 A P p).symm hwr hmv
  have hAll:Measured3394 A P q b n T (sc M row) s W:=restoredTransport3394 A P q b n T row s W hp hSize (by
    intro x hx
    by_cases he:x=A.succ p
    · subst x;exact pairBits3269 A P W W _ _ (M).one hOne hWrite
    · exact hKeep x hx he)
  have hr:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
  rw [hr] at hAll hst' hHead hInNext
  rw [scEq3005 A P n] at hInNext
  refine ⟨p,?_,hst',hInNext,hHead,hAll⟩
  rw [succ_add A C,←(C).addS]
  exact hold

include P in
theorem backAll3394(s q b n T start e W F exit:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:LenBackTable3386 A P q b e W exit)
    (hStay:InputStayTable3394 A P q b e)
    (hq:ltP A B q)(hEnd:leP A (A.add start s) T)
    (hSize:leP A (A.succ s) T)
    (hBase:BackWidthCore3394 A P A.zero s q b n T start W):
    BackWidthCore3394 A P s s q b n T start W:=by
  let ρ:=restoreBaseEnv3346 A s q b n T start W
  have hb:feval E (Arithmetic.push A.zero ρ) backD3394:=
    (backExact3394 A P _ _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k ρ) backD3394):
      feval E (Arithmetic.push (A.succ k) ρ) backD3394:=by
    apply (backExact3394 A P _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k s:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact backAdvance3394 A P k s q b n T start e W F exit hTrace hTable hStay hq hlt hi hSize
      ((backExact3394 A P _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
  exact (backExact3394 A P _ _ _ _ _ _ _ _).mp (expanded_induction A C backD3394 ρ hb hs s) (le_refl A C _)

include P in
theorem backExit3394(s q b n T start e W F exit:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:LenBackTable3386 A P q b e W exit)
    (hStay:InputStayTable3394 A P q b e)
    (hq:ltP A B q)(hEnd:ltP A (A.add start s) T)
    (hSize:leP A (A.succ s) T)
    (hBase:BackWidthCore3394 A P A.zero s q b n T start W):
    let row:=A.succ (A.add start s)
    (M).bit (stateAtI M q b n T row exit) W∧
    (M).bit (inputAtI M q b n T row (A.succ n)) W∧
    (M).bit (headAtI M q b n T row J A.zero) W∧
    Measured3394 A P q b n T row s W:=by
  obtain ⟨old,hold,hst,hin,hh,hp⟩:=backAll3394 A P s q b n T start e W F exit hTrace hTable hStay hq (lt_le A _ _ hEnd) hSize hBase
  have he:old=A.zero:=add_cancel_left A C _ _ s (hold.trans ((C).add0 s).symm)
  subst old
  let row:=A.add start s
  have hIn':(M).bit (inputAtI M q b n T row (sc M n)) W:=by rw [scEq3005 A P];exact hin
  have hMarker:pairAtI M W (cellAtI M q b n T row J A.zero) (num M 2):=Or.inr (Or.inr ⟨rfl,hp.2.1.1,hp.2.1.2⟩)
  obtain ⟨r,hw,hInNext,hwr,_,hExit⟩:=lenBackInputLive3394 A P q b n T e W F row A.zero (num M 2) exit hTrace hTable hStay hq hEnd (zero_le A C _) hst hIn' hh hMarker
  obtain ⟨hmv,hst'⟩:=hExit rfl
  obtain ⟨new,_,hHead,hm,hCells⟩:=chosenWork3330 A P q b n T row r e W J A.zero (num M 2) (M).one
     (tapeLt3370 A P 3 (by decide)) (hTrace.shape row (lt_le A _ _ hEnd)) hw (zero_le A C _) hh hwr hmv
  have hEq:new=A.zero:=moveUnique3269 A P A.zero new A.zero (M).one hm (Or.inr (Or.inl ⟨rfl,rfl⟩))
  subst new
  have hWrite:pairAtI M W (cellAtI M q b n T (sc M row) J A.zero) (num M 2):=(hCells A.zero (zero_le A C _)).1 rfl
  have hKeep(p:A.α)(hp:leP A p T)(hne:p≠A.zero):=
    (hCells p hp).2 hne
  have hAll:Measured3394 A P q b n T (sc M row) s W:=restoredTransport3394 A P q b n T row s W hp hSize (by
    intro p hx
    by_cases he:p=A.zero
    · subst p;exact pairBits3269 A P W W _ _ (num M 2) hMarker hWrite
    · exact hKeep p hx he)
  rw [scEq3005 A P row] at hst' hHead hAll hInNext
  rw [scEq3005 A P n] at hInNext
  exact ⟨hst',hInNext,hHead,hAll⟩

#print axioms restoredTransport3394
#print axioms backAdvance3394
#print axioms backAll3394
#print axioms backExit3394
end ATG.PAResearch.L3394
