import SearchHot3403
import SearchStatic3403
namespace ATG.PAResearch.Z3403
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.A3377
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

include P in
theorem initRowExact3403(q b n T V:A.α)
    (bits:∀a,ltP A a (sRowSize M q n T)→
      ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) A.zero a) V↔InitHot A P q n T a)):
    (∀s,leP A s (sc M q)→((M).bit (sStateAt M q b n T A.zero s) V↔s=A.zero))∧
    (∀h,leP A h (sc M n)→((M).bit (sInputAt M q b n T A.zero h) V↔h=A.zero))∧
    (∀j p,ltP A j (num M 2)→leP A p T→((M).bit (sHeadAt M q b n T A.zero j p) V↔p=A.zero))∧
    (∀j p,ltP A j (num M 2)→leP A p T→pairAtI M V (sCellAt M q b n T A.zero j p) A.zero)∧
    (∀l,leP A l T→((M).bit (sOutLen M q b n T A.zero l) V↔l=A.zero))∧
    ∀l,leP A l T→¬(M).bit (sOutBit M q b n T A.zero l) V:=by
  have iH:leP A (sInputBase A P q) (sHeadBase M q n):=add_ge_left A _ _
  have hC:leP A (sHeadBase M q n) (sCellBase M q n T):=add_ge_left A _ _
  have cO:leP A (sCellBase M q n T) (sOutBase M q n T):=add_ge_left A _ _
  have oW:leP A (sOutBase M q n T) (sRowSize M q n T):=add_ge_left A _ _
  have lW:leP A (sBitBase A P q n T) (sRowSize M q n T):=by
    obtain ⟨hl,hu⟩:=bitRange A P q n T A.zero (zero_le A C _)
    exact le_trans A C _ _ _ hl (lt_le A _ _ hu)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    rw [(searchAddresses A P q b n T A.zero s A.zero A.zero).1]
    exact (bits s (lt_le_trans A C _ _ _ (stateRange A P q s hs).2 (le_trans A C _ _ _ iH (le_trans A C _ _ _ hC (le_trans A C _ _ _ cO oW))))).trans (stateHot A P q n T s hs)
  · intro h hh
    rw [(searchAddresses A P q b n T A.zero A.zero h A.zero).2.1]
    exact (bits _ (lt_le_trans A C _ _ _ (inputRange A P q n h hh).2 (le_trans A C _ _ _ hC (le_trans A C _ _ _ cO oW)))).trans (inputHot A P q n T h hh)
  · intro j p hj hp
    rw [(searchAddresses A P q b n T A.zero j p A.zero).2.2.1]
    exact (bits _ (lt_le_trans A C _ _ _ (headRange A P q n T j p hj hp).2 (le_trans A C _ _ _ cO oW))).trans (headHot A P q n T j p hj hp)
  · intro j p hj hp
    have h0:ltP A A.zero (num M 2):=numeralLt A P 0 2 (by decide)
    have h1:ltP A (M).one (num M 2):=by rw [←show num M 1=(M).one from zero_add A C _];exact numeralLt A P 1 2 (by decide)
    refine Or.inl ⟨rfl,?_,?_⟩
    · rw [(searchAddresses A P q b n T A.zero j p A.zero).2.2.2.1 rfl]
      exact fun hb=>cellHot A P q n T j p A.zero hj hp h0 ((bits _ (lt_le_trans A C _ _ _ (cellRange A P q n T j p A.zero hj hp h0).2 oW)).mp hb)
    · rw [(searchAddresses A P q b n T A.zero j p (M).one).2.2.2.2.1 rfl]
      exact fun hb=>cellHot A P q n T j p (M).one hj hp h1 ((bits _ (lt_le_trans A C _ _ _ (cellRange A P q n T j p (M).one hj hp h1).2 oW)).mp hb)
  · intro l hl
    rw [(searchAddresses A P q b n T A.zero A.zero l A.zero).2.2.2.2.2.1]
    exact (bits _ (lt_le_trans A C _ _ _ (lenRange A P q n T l hl).2 lW)).trans (lenHot A P q n T l hl)
  · intro l hl
    rw [(searchAddresses A P q b n T A.zero A.zero l A.zero).2.2.2.2.2.2]
    exact fun hb=>bitHot A P q n T l hl ((bits _ (bitRange A P q n T l hl).2).mp hb)

include P in
theorem actualSearchInitialGrid3403(q b n T e R F:A.α)
    (hStatic:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e R F) (staticFormula .search))
    (hF:(M).length F=sc M n)(hmF:(M).bit n F):
    ∃W,SearchPrefix3399 A P q b n T A.zero e W F:=by
  let B:=rankSize2965 A P q b
  let d:=sRowSize M q n T
  obtain ⟨W,hW,hRank,hRows⟩:=markedRowGrid2965 A P initialHotD (bitD (.var 1) (.var 0))
    B (A.succ T) d (hotEnv A P q n T R)
  have hR:∀a,ltP A a B→((M).bit a W↔(M).bit a R):=by
    intro a ha;rw [hRank a ha,bitD_internal E H Q];rfl
  have hLen:(M).length W=sc M (searchArea3399 A P q b n T):=by
    rw [hW,scEq3005 A P,searchArea3399,scEq3005 A P]
    rfl
  have hMark:(M).bit (searchArea3399 A P q b n T) W:=actual_last_bit A P _ _ (by rw [←scEq3005 A P];exact hLen)
  have hWB:leP A B ((M).length W):=by
    rw [hW];exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hKeep:=staticSearchKeep3403 A P q b n T e R W F hStatic hWB hR
  have bits:∀a,ltP A a d→((M).bit (rowAddr2965 A B d A.zero a) W↔InitHot A P q n T a):=by
    intro a ha
    exact (hRows A.zero a (succ_pos A C _) ha).trans (initialHotExact A P q n T R A.zero a)
  obtain ⟨hS,hIn,hH,hC,hL,hB⟩:=initRowExact3403 A P q b n T W bits
  have hShape:sShape M q b n T A.zero W:=by
    refine ⟨⟨A.zero,zero_le A C _,hS⟩,⟨A.zero,zero_le A C _,hIn⟩,?_,
      ⟨A.zero,zero_le A C _,zero_le A C _,hL,fun j hj _=>hB j hj⟩⟩
    intro j _ hj
    have hJ:ltP A j (num M 2):=(strictPA3085 A P _ _).mp hj
    exact ⟨⟨A.zero,zero_le A C _,zero_le A C _,fun p hp=>hH j p hJ hp⟩,
      fun p hp=>⟨A.zero,zero_le A C _,hC j p hJ hp⟩⟩
  have hInit:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .search 0):=by
    have hs: (M).bit (sStateAt M q b n T A.zero A.zero) W:=(hS _ (zero_le A C _)).mpr rfl
    have hi: (M).bit (sInputAt M q b n T A.zero A.zero) W:=(hIn _ (zero_le A C _)).mpr rfl
    have hl: (M).bit (sOutLen M q b n T A.zero A.zero) W:=(hL _ (zero_le A C _)).mpr rfl
    have hh:∀j,ltP A j (num M 2)→(M).bit (sHeadAt M q b n T A.zero j A.zero) W:=
      fun j hj=>(hH j A.zero hj (zero_le A C _)).mpr rfl
    simp [dynInitial,Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
      numeral,evalNumeral,push,dynState,dynIn,dynHead,dynCell,dynOutLen,dynBase,
      dynRowSize,dynRankSize,dynOutBase,dynCellBase,dynHeadBase,dynT,dynB,dynN,dynQ,dynK,tapes,fields,
      sc,sHeadBase,sCellBase,sOutBase,sRowSize,sRowBase,sOutLen,sStateAt,sInputAt,sHeadAt,sCellAt,
      existsN,all,imp,lt,twoBitValue,pairAtI,ltI,and_imp] at hs hi hl hh hC ⊢
    refine ⟨hs,hi,?_,hl⟩
    intro j hj hne
    have hJ:ltP A j (num M 2):=(strictPA3085 A P _ _).mp ⟨hj,hne⟩
    refine ⟨hh j hJ,?_⟩
    intro p hp
    rcases hC j p hJ hp with h|h|h
    · exact Or.inl h.2
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine ⟨W,hKeep,hF,hmF,hLen,hMark,hInit,?_,?_⟩
  · intro i hi
    have he:i=A.zero:=le_antisymm A C _ _ hi (zero_le A C _)
    subst i;exact hShape
  · intro i hi
    exact False.elim (not_lt_zero A C _ hi)

#print axioms initRowExact3403
#print axioms actualSearchInitialGrid3403
end ATG.PAResearch.Z3403
