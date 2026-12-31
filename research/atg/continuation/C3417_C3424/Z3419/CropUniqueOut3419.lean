import CropUniqueFields3419
namespace ATG.PAResearch.Z3419
open ATG.PAResearch.Z3411
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3269
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem searchCropOutUnique3419(q b n T Z i r e W V:A.α)
    (hz:leP A Z T)
    (S:SearchCropSame3419 A P q b n T Z i W V)
    (hs:sOutputShape M q b n T i W)
    (hsW:sOutputShape M q b n T (sc M i) W)(hsV:sOutputShape M q b n Z (sc M i) V)
    (hW:sNextOut M q b n T i r e W)(hV:sNextOut M q b n Z i r e V):
    (∀j,leP A j Z→((M).bit (sOutLen M q b n Z (sc M i) j) V↔(M).bit (sOutLen M q b n T (sc M i) j) W))∧
    ∀j,leP A j Z→((M).bit (sOutBit M q b n Z (sc M i) j) V↔(M).bit (sOutBit M q b n T (sc M i) j) W):=by
  obtain ⟨old,hold,hOld,new,hnew,hNew,act,hact,hAct,hr,hpre⟩:=hW
  obtain ⟨old',hold',hOld',new',hnew',hNew',act',hact',hAct',hr',hpre'⟩:=hV
  obtain ⟨ol,hol,holT,hot,_⟩:=hs
  have eqo:old=old':=((hot old hold).mp hOld).trans ((hot old' (le_trans A C _ _ _ hold' hz)).mp ((S.len old' hold').mp hOld')).symm
  subst old'
  have eqact:=pairUnique3229 A P e _ act act' hAct hAct'
  subst act'
  have eqn:new=new':=by
    rcases hr with ⟨ha,he⟩|⟨ha,he,_⟩ <;> rcases hr' with ⟨ha',he'⟩|⟨ha',he',_⟩
    · exact he.trans he'.symm
    · exact False.elim (ha' ha)
    · exact False.elim (ha ha')
    · exact he.trans he'.symm
  subst new'
  obtain ⟨lW,hlW,hlWT,hotW,tailW⟩:=hsW
  obtain ⟨lV,hlV,hlVT,hotV,tailV⟩:=hsV
  have heW:new=lW:=(hotW new hnew).mp hNew
  have heV:new=lV:=(hotV new hnew').mp hNew'
  subst lW;subst lV
  refine ⟨fun j hj=>(hotV j hj).trans (hotW j (le_trans A C _ _ _ hj hz)).symm,?_⟩
  intro j hj
  by_cases hlt:ltP A j old
  · have hl:ltI M j old:=(strictPA3085 A P _ _).mpr hlt
    exact (hpre' j hj hl).symm.trans ((S.out j hj).trans (hpre j (le_trans A C _ _ _ hj hz) hl))
  · have hge:leP A old j:=not_lt_le A C _ _ hlt
    rcases hr with ⟨ha,he⟩|⟨ha,he,hbit⟩
    · have hn:leP A new j:=he.symm ▸ hge
      exact ⟨fun h=>False.elim (tailV j hj hn h),fun h=>False.elim (tailW j (le_trans A C _ _ _ hj hz) hn h)⟩
    · rcases hr' with ⟨ha',_⟩|⟨_,_,hbit'⟩
      · exact False.elim (ha ha')
      · by_cases hjold:j=old
        · subst j
          exact hbit'.trans hbit.symm
        · have hlt':ltP A old j:=(strictPA3085 A P _ _).mp ⟨hge,Ne.symm hjold⟩
          have hn:leP A new j:=by rw [he,scEq3005 A P];exact (succ_le_lt A C _ _).mpr hlt'
          exact ⟨fun h=>False.elim (tailV j hj hn h),fun h=>False.elim (tailW j (le_trans A C _ _ _ hj hz) hn h)⟩

#print axioms searchCropOutUnique3419
end ATG.PAResearch.Z3419
