import PaperIIHardConventional1073
import PaperIIPCMRecordLocal
import PaperIHorizonRecords1072
import PaperIIPCMConditionalWord

namespace ATG.PaperII.HardPortfolioNative1073
open PaperI.Native PCMKernelClosure PCMEnum PCMClocked
open AnchorNegativeTrace1073 HardConventional1073
open Set Filter HardAnchor1072 ConePackedFilter
set_option maxHeartbeats 1500000
abbrev V := RawParser.verify

theorem ordinary_data (f : Word→Word) (hf : ordinaryFP f) : WRep f := by
  obtain ⟨j,rfl⟩:=hf
  exact PCMRunSearchFull.runSearch (routineAt j)

theorem data_marked_to_FP (f : Word→Word) (hf : WRep f)
    (hm : ∀ x,∃ w,f x=mark w) : ordinaryFP f := by
  have hr:=PCMWordCompFull.wordComp strip f PCMStrip.strip_rep hf
  obtain ⟨r,hr⟩:=hr
  refine ⟨wordCode (encodeRoutine r),?_⟩
  funext x
  rw [H,routineAt_surjective,hr]
  obtain ⟨w,hw⟩:=hm x
  simp [strip,hw,unmark_mark]

theorem verify_rep (h : Word→Word) (hh : WRep h) : BRep (fun x=>V x (h x)) := by
  have hp:=PCMPairFull.pair id h PCMIdentity.identity_rep hh
  simpa [verifyPair,left_pair,right_pair] using PCMBooleanComp.boolComp _ _ PCMVerifyFull.verify hp

theorem portfolio_data (l : List (Word→Word)) (hl : ∀ h∈l,ordinaryFP h) :
    WRep (runPortfolio V [true] l) := by
  induction l with
  | nil=>exact ProducerBasic.const_rep [true]
  | cons h l ih=>
    have hh:=ordinary_data h (hl h (by simp))
    have ht:=ih (fun f hf=>hl f (List.mem_cons_of_mem _ hf))
    simpa [runPortfolio,firstValid] using
      PCMConditionalWord.ifWord_rep (fun x=>V x (h x)) h (runPortfolio V [true] l)
        (verify_rep h hh) hh ht

theorem portfolio_marked (l : List (Word→Word)) (x : Word) :
    ∃ w,runPortfolio V [true] l x=mark w := by
  induction l with
  | nil=>exact ⟨[],rfl⟩
  | cons h l ih=>
    by_cases hv : V x (h x)=true
    · obtain ⟨w,hw,_⟩:=(RawParser.verify_iff _ _).mp hv
      exact ⟨w,by simp [runPortfolio,firstValid,hv,mark,hw]⟩
    · simpa [runPortfolio,firstValid,hv] using ih

noncomputable def pick (x : Word) : Word := by
  classical
  exact if h : ∃ w,V x w=true then Classical.choose h else [true]

theorem pick_correct (x : Word) (h : ∃ w,V x w=true) : V x (pick x)=true := by
  simp [pick,h,Classical.choose_spec h]

theorem pick_marked (x : Word) : ∃ w,pick x=mark w := by
  classical
  by_cases h : ∃ w,V x w=true
  · obtain ⟨w,hw,_⟩:=(RawParser.verify_iff _ _).mp (pick_correct x h)
    exact ⟨w,hw.symm⟩
  · exact ⟨[],by simp [pick,h,mark]⟩

noncomputable def patch (l : List Word) (h : Word→Word) (x : Word) : Word := by
  classical
  exact if x∈l then pick x else h x

theorem patch_data (l : List Word) (h : Word→Word) (hh : WRep h) : WRep (patch l h) := by
  induction l with
  | nil=>simpa [patch] using hh
  | cons a l ih=>
    have hr:=PCMConditionalWord.ifWord_rep (PCMRecordLocal.eqConst a)
      (fun _=>pick a) (patch l h) (PCMRecordLocal.eqConst_rep a)
      (ProducerBasic.const_rep (pick a)) ih
    have he : (fun x=>if PCMRecordLocal.eqConst a x then pick a else patch l h x)=patch (a::l) h:=by
      funext x
      by_cases hx:x=a
      · subst x; simp [PCMRecordLocal.eqConst,patch]
      · simp [PCMRecordLocal.eqConst,patch,hx]
    rwa [he] at hr

theorem patch_marked (l : List Word) (h : Word→Word)
    (hh : ∀ x,∃ w,h x=mark w) : ∀ x,∃ w,patch l h x=mark w := by
  intro x
  by_cases hx:x∈l
  · simpa [patch,hx] using pick_marked x
  · simpa [patch,hx] using hh x

theorem hard_portfolio_conventional (hne : PNP.Complexity.PneqNP)
    (l : List (Word→Word)) (hl : ∀ h∈l,ordinaryFP h) (n : Nat) :
    ∃ x,n<x.length ∧ (∃ w,V x w=true) ∧ ∀ h∈l,V x (h x)≠true := by
  classical
  by_contra hn
  let h:=runPortfolio V [true] l
  let ls:=ATG.PaperIHorizonRecords1072.allWords n
  let solver:=patch ls h
  have hf : ordinaryFP solver :=
    data_marked_to_FP _ (patch_data ls h (portfolio_data l hl)) (patch_marked ls h (portfolio_marked l))
  apply conventional_no_uniform_raw_search hne
  refine ⟨solver,hf,?_⟩
  intro x hpos
  by_cases hmem:x∈ls
  · simpa [solver,patch,hmem] using pick_correct x hpos
  · have hgt:n<x.length := by
      by_contra he
      exact hmem (ATG.PaperIHorizonRecords1072.words_mem n x (by omega))
    have hsuccess : ∃ t∈l,V x (t x)=true := by
      by_contra hh
      exact hn ⟨x,hgt,hpos,fun t ht hv=>hh ⟨t,ht,hv⟩⟩
    obtain ⟨t,ht,hv⟩:=hsuccess
    simp only [solver,patch,hmem,if_false,h,runPortfolio]
    exact firstValid_verifies V x [true] _ ⟨t x,List.mem_map.mpr ⟨t,ht,rfl⟩,hv⟩

theorem actual_conventional_hard_anchor (hne : PNP.Complexity.PneqNP) :
    ∃ U : Ultrafilter Word,(∀ n,{x | n<x.length}∈(U : Filter Word)) ∧
      neg U ordinaryFP id ∧ DescentJoin1073.ambient U id := by
  have hb : (hardBasis ordinaryFP).filter.NeBot := by
    constructor
    intro h
    have he : (∅ : Set Word)∈(hardBasis ordinaryFP).filter := by rw [h]; exact Filter.mem_bot
    obtain ⟨z,⟨n,l,hl,rfl⟩,hs⟩:=((hardBasis ordinaryFP).mem_filter_iff).mp he
    obtain ⟨x,hx⟩:=hard_portfolio_conventional hne l hl n
    exact hs (show x∈hardSlice n l from hx)
  obtain ⟨U,hU⟩:=Filter.exists_ultrafilter_iff.mpr hb
  exact ⟨U,HardCommonDescent1073.hard_region_all ordinaryFP U hU⟩

#print axioms ordinary_data
#print axioms data_marked_to_FP
#print axioms verify_rep
#print axioms portfolio_data
#print axioms portfolio_marked
#print axioms pick_correct
#print axioms pick_marked
#print axioms patch_data
#print axioms patch_marked
#print axioms hard_portfolio_conventional
#print axioms actual_conventional_hard_anchor
end ATG.PaperII.HardPortfolioNative1073
