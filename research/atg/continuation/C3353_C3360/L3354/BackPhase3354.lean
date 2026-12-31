import BackSyntax3354
import FiniteRank3346
namespace ATG.PAResearch.L3354
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3338 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 4
local notation "B" => num M 17

-- Exact finite state17 rewind rule: nonmarker echo+left, marker echo+right
-- to the designated actual exit state. No state-path result assumed.
def BackTable3354(q b e W exit:A.α):Prop:=
  ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
    leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→
    let r:=scanRowI M B a w0 w1 w2 w3 w4
    pairAtI M e (actionAtI M q b r J) w4∧
    (w4≠num M 2→destRel3229 A P q b e W r B∧
        pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) A.zero)∧
    (w4=num M 2→destRel3229 A P q b e W r exit∧
        pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) (num M 2))

include P in
theorem backLive3354(q b n T e W F i old v exit:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:BackTable3354 A P q b e W exit)
    (hq:ltP A B q)(hi:ltP A i T)(ho:leP A old T)
    (hs:(M).bit (stateAtI M q b n T i B) W)
    (hh:(M).bit (headAtI M q b n T i J old) W)
    (hv:pairAtI M W (cellAtI M q b n T i J old) v):
    ∃r,workI M q b n T i r e W∧pairAtI M e (actionAtI M q b r J) v∧
      (v≠num M 2→pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) A.zero∧
        (M).bit (stateAtI M q b n T (sc M i) B) W)∧
      (v=num M 2→pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) (num M 2)∧
        (M).bit (stateAtI M q b n T (sc M i) exit) W):=by
  have hShape:=hTrace.shape i (lt_le A _ _ hi)
  obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
  obtain ⟨st0,_,hstU⟩:=hShape.1
  have hsB:leP A B (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
  have he:st=B:=((hstU st hst).mp hstBit).trans ((hstU B hsB).mp hs).symm
  subst st
  obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
  obtain ⟨old',ho',hh',hv'⟩:=hread.2.2.2.2
  obtain ⟨p,_,_,hp⟩:=(hShape.2.2 J (lt_le A _ _ (stage4Index3346 A P)) ((strictPA3085 A P _ _).mpr (stage4Index3346 A P))).1
  have hoe:old'=old:=((hp old' ho').mp hh').trans ((hp old ho).mp hh).symm
  subst old'
  have he:w4=v:=pairUnique3229 A P W _ _ _ hv' hv
  subst w4
  let r:=scanRowI M B a w0 w1 w2 w3 v
  obtain ⟨hWr,hBack,hExit⟩:=hTable a w0 w1 w2 w3 v ha hw0 hw1 hw2 hw3 hw4
  obtain ⟨st,hst,hstBit,hRank⟩:=hnext
  have hActual:destRel3229 A P q b e W r st:=⟨by rw [←scEq3005 A P];exact hst,
    fun j hj=>hRank j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  have hr:=scanBound3237 A P B q a w0 w1 w2 w3 v hq ha hw0 hw1 hw2 hw3 hw4
  refine ⟨r,hwork,hWr,?_,?_⟩
  · intro hn
    obtain ⟨hd,hm⟩:=hBack hn
    have hEq:=codeDestCopies3237 A P q b e W W r st B hTrace.static hTrace.static hr hActual hd
    exact ⟨hm,hEq ▸ hstBit⟩
  · intro hm
    obtain ⟨hd,hmv⟩:=hExit hm
    have hEq:=codeDestCopies3237 A P q b e W W r st exit hTrace.static hTrace.static hr hActual hd
    exact ⟨hmv,hEq ▸ hstBit⟩

-- Any row that echoes the scanned trit and preserves every other cell
-- preserves the entire already-restored stage tape.
include P in
theorem restoredTransport3354(q b n T row s W:A.α)
    (hpast:Restored3354 A P q b n T row s W)
    (hSize:leP A (A.succ s) T)
    (hkeep:∀p,leP A p T→
      ((M).bit (cellAtI M q b n T row J p) W↔(M).bit (cellAtI M q b n T (sc M row) J p) W)∧
      ((M).bit (sc M (cellAtI M q b n T row J p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M row) J p)) W)):
    Restored3354 A P q b n T (sc M row) s W:=by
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
theorem backAdvance3354(k s q b n T start e W F exit:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:BackTable3354 A P q b e W exit)
    (hq:ltP A B q)(hk:ltP A k s)(hi:ltP A (A.add start k) T)
    (hSize:leP A (A.succ s) T)
    (h:BackCore3354 A P k s q b n T start W):
    BackCore3354 A P (A.succ k) s q b n T start W:=by
  obtain ⟨old,hold,hst,hh,hp⟩:=h
  obtain ⟨p,hpEq⟩:=hk
  have he:old=A.succ p:=add_cancel_left A C _ _ k (hold.trans hpEq.symm)
  subst old
  let row:=A.add start k
  have hpS:leP A (A.succ p) s:=by rw [←hold];exact add_ge_right A C _ _
  have hpl:ltP A p s:=(succ_le_lt A C _ _).mp hpS
  have ho:leP A (A.succ p) T:=le_trans A C _ _ _ hpS (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C s)) hSize)
  have hBits:=hp.1 p hpl
  have hOne:pairAtI M W (cellAtI M q b n T row J (A.succ p)) (M).one:=Or.inr (Or.inl ⟨rfl,hBits.1,hBits.2⟩)
  obtain ⟨r,hw,hwr,hBack,_⟩:=backLive3354 A P q b n T e W F row (A.succ p) (M).one exit hTrace hTable hq hi ho hst hh hOne
  obtain ⟨hmv,hst'⟩:=hBack (digitSeparation3269 A P).2.2
  obtain ⟨_,hHead,hWrite,hKeep⟩:=overwriteLeft3338 A P q b n T row r e W J (A.succ p) p (M).one
    (stage4Index3346 A P) (hTrace.shape row (lt_le A _ _ hi)) hw ho hh (scEq3005 A P p).symm hwr hmv
  have hAll:Restored3354 A P q b n T (sc M row) s W:=restoredTransport3354 A P q b n T row s W hp hSize (by
    intro x hx
    by_cases he:x=A.succ p
    · subst x;exact pairBits3269 A P W W _ _ (M).one hOne hWrite
    · exact hKeep x hx he)
  have hr:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
  rw [hr] at hAll hst' hHead
  refine ⟨p,?_,hst',hHead,hAll⟩
  rw [succ_add A C,←(C).addS]
  exact hold

include P in
theorem backAll3354(s q b n T start e W F exit:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:BackTable3354 A P q b e W exit)
    (hq:ltP A B q)(hEnd:leP A (A.add start s) T)
    (hSize:leP A (A.succ s) T)
    (hBase:BackCore3354 A P A.zero s q b n T start W):
    BackCore3354 A P s s q b n T start W:=by
  let ρ:=restoreBaseEnv3346 A s q b n T start W
  have hb:feval E (Arithmetic.push A.zero ρ) backD3354:=
    (backExact3354 A P _ _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k ρ) backD3354):
      feval E (Arithmetic.push (A.succ k) ρ) backD3354:=by
    apply (backExact3354 A P _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k s:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact backAdvance3354 A P k s q b n T start e W F exit hTrace hTable hq hlt hi hSize
      ((backExact3354 A P _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
  exact (backExact3354 A P _ _ _ _ _ _ _ _).mp (expanded_induction A C backD3354 ρ hb hs s) (le_refl A C _)

include P in
theorem backExit3354(s q b n T start e W F exit:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:BackTable3354 A P q b e W exit)
    (hq:ltP A B q)(hEnd:ltP A (A.add start s) T)
    (hSize:leP A (A.succ s) T)
    (hBase:BackCore3354 A P A.zero s q b n T start W):
    let row:=A.succ (A.add start s)
    (M).bit (stateAtI M q b n T row exit) W∧
    (M).bit (headAtI M q b n T row J (M).one) W∧
    Restored3354 A P q b n T row s W:=by
  obtain ⟨old,hold,hst,hh,hp⟩:=backAll3354 A P s q b n T start e W F exit hTrace hTable hq (lt_le A _ _ hEnd) hSize hBase
  have he:old=A.zero:=add_cancel_left A C _ _ s (hold.trans ((C).add0 s).symm)
  subst old
  let row:=A.add start s
  have hMarker:pairAtI M W (cellAtI M q b n T row J A.zero) (num M 2):=Or.inr (Or.inr ⟨rfl,hp.2.1.1,hp.2.1.2⟩)
  obtain ⟨r,hw,hwr,_,hExit⟩:=backLive3354 A P q b n T e W F row A.zero (num M 2) exit hTrace hTable hq hEnd (zero_le A C _) hst hh hMarker
  obtain ⟨hmv,hst'⟩:=hExit rfl
  obtain ⟨_,hHead,hWrite,hKeep⟩:=overwriteRight3338 A P q b n T row r e W J A.zero (num M 2)
    (stage4Index3346 A P) (hTrace.shape row (lt_le A _ _ hEnd)) hw (zero_le A C _) hh hwr hmv
  have hAll:Restored3354 A P q b n T (sc M row) s W:=restoredTransport3354 A P q b n T row s W hp hSize (by
    intro p hx
    by_cases he:p=A.zero
    · subst p;exact pairBits3269 A P W W _ _ (num M 2) hMarker hWrite
    · exact hKeep p hx he)
  rw [scEq3005 A P row] at hst' hHead hAll
  rw [scEq3005 A P A.zero] at hHead
  exact ⟨hst',hHead,hAll⟩

#print axioms backLive3354
#print axioms restoredTransport3354
#print axioms backAdvance3354
#print axioms backAll3354
#print axioms backExit3354
end ATG.PAResearch.L3354
