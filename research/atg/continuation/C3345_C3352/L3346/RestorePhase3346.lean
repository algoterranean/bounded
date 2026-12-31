import RestoreSyntax3346
namespace ATG.PAResearch.L3346
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3338
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 4
local notation "S" => num M 15
local notation "Z" => num M 17

-- This is the actual *finite row truth-table identity* for full O:
-- when state15 sees stage slot0/1, stay15 write1 moveR;
-- marker2 exits to17 write2 moveL. It does not assert any phase run.
def RestoreTable3346(q b e W:A.α):Prop:=
  ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
    leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→
    let r:=scanRowI M S a w0 w1 w2 w3 w4
    (w4≠num M 2→destRel3229 A P q b e W r S∧pairAtI M e (actionAtI M q b r J) (M).one∧
      pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) (num M 2))∧
    (w4=num M 2→destRel3229 A P q b e W r Z∧pairAtI M e (actionAtI M q b r J) (num M 2)∧
      pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) A.zero)

include P in
theorem stage4Index3346:ltP A J (num M 5):=by
  rw [numSucc2973 A P 4]
  exact lt_self_succ A C _

-- Derive the matching physical row from actual decoded liveI, not an
-- externally chosen transition. Destination uniqueness uses actual rank.
include P in
theorem restoreLive3346(q b n T e W F i old:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:RestoreTable3346 A P q b e W)
    (hq:ltP A S q)(hi:ltP A i T)(ho:leP A old T)
    (hs:(M).bit (stateAtI M q b n T i S) W)
    (hh:(M).bit (headAtI M q b n T i J old) W)
    (hNon:¬(M).bit (cellAtI M q b n T i J old) W):
    ∃r,workI M q b n T i r e W∧
       pairAtI M e (actionAtI M q b r J) (M).one∧
       pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) (num M 2)∧
       (M).bit (stateAtI M q b n T (sc M i) S) W:=by
  have hShape:=hTrace.shape i (lt_le A _ _ hi)
  obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
  obtain ⟨st0,_,hstU⟩:=hShape.1
  have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
  have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
  subst st
  obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
  obtain ⟨old',ho',hh',hv⟩:=hread.2.2.2.2
  obtain ⟨p,_,_,hp⟩:=(hShape.2.2 J (lt_le A _ _ (stage4Index3346 A P)) ((strictPA3085 A P _ _).mpr (stage4Index3346 A P))).1
  have hoe:old'=old:=((hp old' ho').mp hh').trans ((hp old ho).mp hh).symm
  subst old'
  have hw4ne:w4≠num M 2:=by
    intro h
    subst w4
    rcases hv with ⟨he,_,_⟩|⟨he,_,_⟩|⟨_,hbit,_⟩
    · exact (digitSeparation3269 A P).2.1 he.symm
    · exact (digitSeparation3269 A P).2.2 he.symm
    · exact hNon hbit
  let r:=scanRowI M S a w0 w1 w2 w3 w4
  obtain ⟨hDest,hWr,hMv⟩:=(hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4).1 hw4ne
  obtain ⟨st,hst,hstBit,hRank⟩:=hnext
  have hActual:destRel3229 A P q b e W r st:=⟨by rw [←scEq3005 A P];exact hst,
    fun j hj=>hRank j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
  have hEq:=codeDestCopies3237 A P q b e W W r st S hTrace.static hTrace.static hr hActual hDest
  subst st
  exact ⟨r,hwork,hWr,hMv,hstBit⟩

include P in
theorem restoreMarkerLive3346(q b n T e W F i old:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:RestoreTable3346 A P q b e W)
    (hq:ltP A S q)(hi:ltP A i T)(ho:leP A old T)
    (hs:(M).bit (stateAtI M q b n T i S) W)
    (hh:(M).bit (headAtI M q b n T i J old) W)
    (hMarker:twoBits3346 A P W (cellAtI M q b n T i J old)):
    ∃r,workI M q b n T i r e W∧
       pairAtI M e (actionAtI M q b r J) (num M 2)∧
       pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) A.zero∧
       (M).bit (stateAtI M q b n T (sc M i) Z) W:=by
  have hShape:=hTrace.shape i (lt_le A _ _ hi)
  obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
  obtain ⟨st0,_,hstU⟩:=hShape.1
  have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
  have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
  subst st
  obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
  obtain ⟨old',ho',hh',hv⟩:=hread.2.2.2.2
  obtain ⟨p,_,_,hp⟩:=(hShape.2.2 J (lt_le A _ _ (stage4Index3346 A P)) ((strictPA3085 A P _ _).mpr (stage4Index3346 A P))).1
  have hoe:old'=old:=((hp old' ho').mp hh').trans ((hp old ho).mp hh).symm
  subst old'
  have hv2:pairAtI M W (cellAtI M q b n T i J old) (num M 2):=Or.inr (Or.inr ⟨rfl,hMarker.1,hMarker.2⟩)
  have hw4eq:w4=num M 2:=pairUnique3229 A P W _ _ _ hv hv2
  let r:=scanRowI M S a w0 w1 w2 w3 w4
  obtain ⟨hDest,hWr,hMv⟩:=(hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4).2 hw4eq
  obtain ⟨st,hst,hstBit,hRank⟩:=hnext
  have hActual:destRel3229 A P q b e W r st:=⟨by rw [←scEq3005 A P];exact hst,
    fun j hj=>hRank j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
  have hEq:=codeDestCopies3237 A P q b e W W r st Z hTrace.static hTrace.static hr hActual hDest
  subst st
  exact ⟨r,hwork,hWr,hMv,hstBit⟩

-- Native row writes 1 (actual physical pair) and advances one. Restore
-- invariants include unvisited slots' high bit zero, both sentinels,
-- actual state15, and entire restored prefix. No phase end assumed.
include P in
theorem restoreAdvance3346(k s q b n T start e W F:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:RestoreTable3346 A P q b e W)
    (hq:ltP A S q)(hk:ltP A k s)(hi:ltP A (A.add start k) T)
    (hSize:leP A (A.succ s) T)
    (h:RestoreCore3346 A P k s q b n T start W):
    RestoreCore3346 A P (A.succ k) s q b n T start W:=by
  let row:=A.add start k
  have hks:leP A (A.succ k) s:=(succ_le_lt A C _ _).mpr hk
  have ho:leP A (A.succ k) T:=le_trans A C _ _ _ hks (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C s)) hSize)
  obtain ⟨hst,hh,hVis,hUn,hL,hR⟩:=h
  obtain ⟨r,hw,hwr,hmv,hst'⟩:=restoreLive3346 A P q b n T e W F row (A.succ k) hTrace hTable hq hi ho hst hh (hUn k (le_refl A C _) hk)
  obtain ⟨_,hhead,hwrite,hkeep⟩:=overwriteRight3338 A P q b n T row r e W J (A.succ k) (M).one
    (stage4Index3346 A P) (hTrace.shape row (lt_le A _ _ hi)) hw ho hh hwr hmv
  have hrow:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
  rw [hrow] at hst' hhead hwrite hkeep
  rw [scEq3005 A P] at hhead
  refine ⟨hst',hhead,?_,?_,?_,?_⟩
  · intro p hp
    rcases (lt_succ_cases A C _ _).mp hp with hp'|hp'
    · have hne:A.succ p≠A.succ k:=fun he=>((strictPA3085 A P _ _).mpr hp').2 ((C).inj _ _ he)
      have hb:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp') (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C k)) ho)
      have hBits:=hkeep (A.succ p) hb hne
      obtain ⟨h0,h1⟩:=hVis p hp'
      exact ⟨fun hb=>h0 (hBits.1.mpr hb),hBits.2.mp h1⟩
    · subst p
      rcases hwrite with ⟨he,_,_⟩|⟨_,h0,h1⟩|⟨he,_,_⟩
      · exact False.elim ((digitSeparation3269 A P).1 he.symm)
      · exact ⟨h0,h1⟩
      · exact False.elim ((digitSeparation3269 A P).2.2 he)
  · intro p hp hpS
    have hpk:ltP A k p:=(succ_le_lt A C _ _).mp hp
    have hne:A.succ p≠A.succ k:=fun he=>((strictPA3085 A P _ _).mpr hpk).2 ((C).inj _ _ he).symm
    have hb:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hpS)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C s)) hSize)
    exact fun hx=>hUn p (lt_le A _ _ hpk) hpS ((hkeep _ hb hne).1.mpr hx)
  · have hkeep0:=hkeep A.zero (zero_le A C _) (Ne.symm (pos_ne_zero A C _ (succ_pos A C _)))
    exact ⟨hkeep0.1.mp hL.1,fun hb=>hL.2 (hkeep0.2.mpr hb)⟩
  · have hne:A.succ s≠A.succ k:=fun he=>((strictPA3085 A P _ _).mpr hk).2 ((C).inj _ _ he).symm
    have hkeepS:=hkeep (A.succ s) hSize hne
    exact ⟨hkeepS.1.mp hR.1,fun hb=>hR.2 (hkeepS.2.mpr hb)⟩

-- Whole arbitrary internal rightward restoration phase from actual
-- packed history, via the literal phase invariant above.
include P in
theorem restoreAll3346(s q b n T start e W F:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:RestoreTable3346 A P q b e W)
    (hq:ltP A S q)(hEnd:leP A (A.add start s) T)
    (hSize:leP A (A.succ s) T)
    (hBase:RestoreCore3346 A P A.zero s q b n T start W):
    RestoreCore3346 A P s s q b n T start W:=by
  let ρ:=restoreBaseEnv3346 A s q b n T start W
  have hb:feval E (Arithmetic.push A.zero ρ) restoreD3346:=
    (restoreExact3346 A P _ _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k ρ) restoreD3346):
      feval E (Arithmetic.push (A.succ k) ρ) restoreD3346:=by
    apply (restoreExact3346 A P _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k s:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact restoreAdvance3346 A P k s q b n T start e W F hTrace hTable hq hlt hi hSize
      ((restoreExact3346 A P _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
  exact (restoreExact3346 A P _ _ _ _ _ _ _ _).mp (expanded_induction A C restoreD3346 ρ hb hs s) (le_refl A C _)

-- Exact next state on the right marker, after all slots restored.
include P in
theorem restoreExit3346(s q b n T start e W F:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:RestoreTable3346 A P q b e W)
    (hq:ltP A S q)(hEnd:ltP A (A.add start s) T)
    (hSize:leP A (A.succ s) T)
    (hBase:RestoreCore3346 A P A.zero s q b n T start W):
    let row:=A.succ (A.add start s)
    (M).bit (stateAtI M q b n T row Z) W∧
    (M).bit (headAtI M q b n T row J s) W∧
    (∀p,ltP A p s→ oneBits3346 A P W (cellAtI M q b n T row J (A.succ p)))∧
    twoBits3346 A P W (cellAtI M q b n T row J A.zero)∧
    twoBits3346 A P W (cellAtI M q b n T row J (A.succ s)):=by
  have Hs:=restoreAll3346 A P s q b n T start e W F hTrace hTable hq (lt_le A _ _ hEnd) hSize hBase
  obtain ⟨hst,hh,hVis,_,hL,hR⟩:=Hs
  let row:=A.add start s
  obtain ⟨r,hw,hwr,hmv,hst'⟩:=restoreMarkerLive3346 A P q b n T e W F row (A.succ s)
    hTrace hTable hq hEnd hSize hst hh hR
  obtain ⟨_,hHead,hWrite,hKeep⟩:=overwriteLeft3338 A P q b n T row r e W J (A.succ s) s (num M 2)
    (stage4Index3346 A P) (hTrace.shape row (lt_le A _ _ hEnd)) hw hSize hh (scEq3005 A P s).symm hwr hmv
  rw [scEq3005 A P row] at hst' hHead hWrite hKeep
  refine ⟨hst',hHead,?_,?_,?_⟩
  · intro p hp
    have hne:A.succ p≠A.succ s:=fun he=>((strictPA3085 A P _ _).mpr hp).2 ((C).inj _ _ he)
    have hb:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C s)) hSize)
    have hBits:=hKeep (A.succ p) hb hne
    obtain ⟨h0,h1⟩:=hVis p hp
    exact ⟨fun hb=>h0 (hBits.1.mpr hb),hBits.2.mp h1⟩
  · have hKeep0:=hKeep A.zero (zero_le A C _) (Ne.symm (pos_ne_zero A C _ (succ_pos A C _)))
    exact ⟨hKeep0.1.mp hL.1,fun hb=>hL.2 (hKeep0.2.mpr hb)⟩
  · rcases hWrite with ⟨he,_,_⟩|⟨he,_,_⟩|⟨_,h0,h1⟩
    · exact False.elim ((digitSeparation3269 A P).2.1 he.symm)
    · exact False.elim ((digitSeparation3269 A P).2.2 he.symm)
    · exact ⟨h0,h1⟩
#print axioms restoreMarkerLive3346
#print axioms restoreExit3346
#print axioms stage4Index3346
#print axioms restoreLive3346
#print axioms restoreAdvance3346
#print axioms restoreAll3346
end ATG.PAResearch.L3346
