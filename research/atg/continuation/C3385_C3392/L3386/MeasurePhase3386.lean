import MeasureSyntax3386
namespace ATG.PAResearch.L3386
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 3

include P in
theorem measureAdvance3386(raw:List Bool)(q b:Nat)(hq:6<q)
    (k n T start W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdMeasure3378 raw q b)(hk:ltP A k n)(hi:ltP A (A.add start k) T)
    (hSize:leP A (A.succ n) T)
    (hCore:MeasureCore3386 A P k n (num M q) (num M b) T start W):
    MeasureCore3386 A P (A.succ k) n (num M q) (num M b) T start W:=by
  let row:=A.add start k
  have hks:leP A (A.succ k) n:=(succ_le_lt A C _ _).mpr hk
  have hPos:leP A (sc M k) T:=by
    rw [scEq3005 A P]
    exact le_trans A C _ _ _ hks (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C n)) hSize)
  obtain ⟨hSt,hIn,hHd,hVis,hMark⟩:=hCore
  have hIn':(M).bit (inputAtI M (num M q) (num M b) n T row (sc M k)) W:=by
    rw [scEq3005 A P];exact hIn
  have hHd':(M).bit (headAtI M (num M q) (num M b) n T row J (sc M k)) W:=by
    rw [scEq3005 A P];exact hHd
  obtain ⟨hs,hin,hhead,hwrite,hkeep⟩:=measureStep3378 A P raw q b hq n T row k W F hTrace hi hk hPos hSt hIn' hHd' hTable
  have hRow:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
  rw [hRow] at hs hin hhead hwrite hkeep
  simp only [scEq3005 A P] at hin hhead
  refine ⟨hs,hin,hhead,?_,?_⟩
  · intro p hp
    rcases (lt_succ_cases A C _ _).mp hp with hp'|hp'
    · have hne:A.succ p≠sc M k:=by
        rw [scEq3005 A P]
        exact fun he=>((strictPA3085 A P _ _).mpr hp').2 ((C).inj _ _ he)
      have hb:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp')
        (le_trans A C _ _ _ (lt_le A _ _ hk) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C n)) hSize))
      obtain ⟨h0,h1⟩:=hVis p hp'
      have hBits:=hkeep (A.succ p) hb hne
      exact ⟨fun hb=>h0 (hBits.1.mp hb),hBits.2.mpr h1⟩
    · subst p
      rw [scEq3005 A P] at hwrite
      rcases hwrite with ⟨he,_,_⟩|⟨_,h0,h1⟩|⟨he,_,_⟩
      · exact False.elim ((digitSeparation3269 A P).1 he.symm)
      · exact ⟨h0,h1⟩
      · exact False.elim ((digitSeparation3269 A P).2.2 he)
  · have hne:A.zero≠sc M k:=by rw [scEq3005 A P];exact Ne.symm (pos_ne_zero A C _ (succ_pos A C _))
    have hBits:=hkeep A.zero (zero_le A C _) hne
    exact ⟨hBits.1.mpr hMark.1,fun hb=>hMark.2 (hBits.2.mp hb)⟩

include P in
theorem measureAll3386(raw:List Bool)(q b:Nat)(hq:6<q)
    (n T start W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdMeasure3378 raw q b)
    (hEnd:leP A (A.add start n) T)(hSize:leP A (A.succ n) T)
    (hBase:MeasureCore3386 A P A.zero n (num M q) (num M b) T start W):
    MeasureCore3386 A P n n (num M q) (num M b) T start W:=by
  let ρ:=measureEnv3386 A n (num M q) (num M b) T start W
  have hb:feval E (Arithmetic.push A.zero ρ) measureD3386:=
    (measureExact3386 A P _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hp:feval E (Arithmetic.push k ρ) measureD3386):
      feval E (Arithmetic.push (A.succ k) ρ) measureD3386:=by
    apply (measureExact3386 A P _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k n:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact measureAdvance3386 A P raw q b hq k n T start W F hTrace hTable hlt hi hSize
      ((measureExact3386 A P _ _ _ _ _ _ _).mp hp (lt_le A _ _ hlt))
  exact (measureExact3386 A P _ _ _ _ _ _ _).mp (expanded_induction A C measureD3386 ρ hb hs n) (le_refl A C _)

include P in
theorem measureExit3386(raw:List Bool)(q b:Nat)(hq:6<q)
    (n T start W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdMeasure3378 raw q b)
    (hEnd:ltP A (A.add start n) T)(hSize:leP A (A.succ n) T)
    (hBase:MeasureCore3386 A P A.zero n (num M q) (num M b) T start W):
    let row:=A.succ (A.add start n)
    let q':=num M q
    let b':=num M b
    (M).bit (stateAtI M q' b' n T row (num M 6)) W∧
    (M).bit (inputAtI M q' b' n T row (A.succ n)) W∧
    (M).bit (headAtI M q' b' n T row J n) W∧
    (∀p,ltP A p n→ oneBits3346 A P W (cellAtI M q' b' n T row J (A.succ p)))∧
    twoBits3346 A P W (cellAtI M q' b' n T row J A.zero)∧
    twoBits3346 A P W (cellAtI M q' b' n T row J (A.succ n)):=by
  classical
  let row:=A.add start n
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  have hC:=measureAll3386 A P raw q b hq n T start W F hTrace hTable (lt_le A _ _ hEnd) hSize hBase
  obtain ⟨hst,hin,hhead,hVis,hMark⟩:=hC
  have hin':(M).bit (inputAtI M q' b' n T row (sc M n)) W:=by rw [scEq3005 A P];exact hin
  obtain ⟨r,hWork,hNext,ha⟩:=measureLive3378 A P raw q b hq n T row n W F hTrace hEnd (le_refl A C _) hst hin' hTable
  simp only [if_true] at ha
  obtain ⟨hs,hwr,hmv,hia⟩:=ha
  obtain ⟨ia,_,hib,p,_,hp,hm⟩:=hNext
  have he:ia=(M).one:=pairUnique3229 A P e _ _ _ hib hia
  subst ia
  have hpEq:p=sc M n:=inputMoveUnique3269 A P (sc M n) p (sc M n) (M).one (sc M n) hm (Or.inr (Or.inl ⟨rfl,rfl⟩))
  subst p
  obtain ⟨_,hh,hw,hkeep⟩:=overwriteLeft3338 A P q' b' n T row r e W J
    (A.succ n) n (num M 2) (tapeLt3370 A P 3 (by decide))
    (hTrace.shape row (lt_le A _ _ hEnd)) hWork hSize hhead (scEq3005 A P n).symm hwr hmv
  rw [scEq3005 A P row] at hs hp hh hw hkeep
  rw [scEq3005 A P n] at hp
  refine ⟨hs,hp,hh,?_,?_,?_⟩
  · intro p hp
    have hne:A.succ p≠A.succ n:=fun he=>((strictPA3085 A P _ _).mpr hp).2 ((C).inj _ _ he)
    have hb:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C n)) hSize)
    have hBits:=hkeep (A.succ p) hb hne
    exact ⟨fun hb=> (hVis p hp).1 (hBits.1.mpr hb),hBits.2.mp (hVis p hp).2⟩
  · have hne:A.zero≠A.succ n:=Ne.symm (pos_ne_zero A C _ (succ_pos A C _))
    have hBits:=hkeep A.zero (zero_le A C _) hne
    exact ⟨hBits.1.mp hMark.1,fun hb=>hMark.2 (hBits.2.mpr hb)⟩
  · rcases hw with ⟨he,_,_⟩|⟨he,_,_⟩|⟨_,h0,h1⟩
    · exact False.elim ((digitSeparation3269 A P).2.1 he.symm)
    · exact False.elim ((digitSeparation3269 A P).2.2 he.symm)
    · exact ⟨h0,h1⟩
#print axioms measureAdvance3386
#print axioms measureAll3386
#print axioms measureExit3386
end ATG.PAResearch.L3386
