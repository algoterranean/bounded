import SearchKeep3404
import OutRule3407
namespace ATG.PAResearch.D3404
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.ROOT3399 ATG.PAResearch.Z3379 ATG.PAResearch.L3237 ATG.PAResearch.ROOT3407
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval beta)
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem searchWorkBelow3404(q n T base width srcI W oa ob na nb wa wb off:A.α)
    (h:WorkRel3404 A P off (sHeadBase M q n) (sCellBase M q n T) (sc M T) base width srcI W oa ob na nb wa wb):
    ltP A off (sOutBase M q n T):=by
  rcases h with ⟨j,p,hj,hp,rfl,_⟩|⟨j,p,r,hj,hp,hr,rfl,_⟩
  · exact lt_le_trans A C _ _ _ (offsetHeadBound3404 A P _ _ _ _ hj hp) (add_ge_left A _ _)
  · exact searchCellBound3404 A P q n T j p r hj (by rw [scEq3005 A P] at hp;exact (lt_succ_le A C _ _).mp hp) hr

structure SearchPacked3404(q b n T src target W V s h oa ob na nb wa wb oldL newL act:A.α):Prop where
  len:(M).length V=sc M (searchArea3399 A P q b n T)
  keep:SearchKeep3404 A P q b n T target W V
  state:∀j,leP A j (sc M q)→((M).bit (sStateAt M q b n T target j) V↔j=s)
  input:∀j,leP A j (sc M n)→((M).bit (sInputAt M q b n T target j) V↔j=h)
  head:∀j p,ltP A j (num M 2)→leP A p T→((M).bit (sHeadAt M q b n T target j p) V↔p=beta E na nb j)
  cell:∀j p r,ltP A j (num M 2)→leP A p T→ltP A r (num M 2)→
    ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) target
      (cellOff3404 A P (sCellBase M q n T) (sc M T) j p r)) V↔
      ((p=beta E oa ob j∧WriteBitI3404 A P r (beta E wa wb j))∨
       (p≠beta E oa ob j∧(M).bit (rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) src
         (cellOff3404 A P (sCellBase M q n T) (sc M T) j p r)) W)))
  outLen:∀j,leP A j T→((M).bit (sOutLen M q b n T target j) V↔j=newL)
  outBit:∀j,leP A j T→((M).bit (sOutBit M q b n T target j) V↔
    (ltP A j oldL∧(M).bit (sOutBit M q b n T src j) W)∨(j=oldL∧act=num M 2))

include P in
theorem packSearchFields3404(q b n T src target W s h oa ob na nb wa wb oldL newL act:A.α)
    (ht:leP A target T)(hs:leP A s (sc M q))(hh:leP A h (sc M n))(hl:leP A newL T):
    ∃V,SearchPacked3404 A P q b n T src target W V s h oa ob na nb wa wb oldL newL act:=by
  let base:=rankSize2965 A P q b
  let width:=sRowSize M q n T
  let HB:=sHeadBase M q n
  let CB:=sCellBase M q n T
  let OB:=sOutBase M q n T
  let ZS:=sc M T
  let QS:=A.add q (num M 2)
  let ρ:=workParams3404 A HB CB ZS base width src W oa ob na nb wa wb OB oldL newL act
  let g:=dor workRule3404 outRule3407
  obtain ⟨V,hV,hRank,hRows⟩:=patchWholeRow3237 A P (controls3237 g) base width
    (A.succ T) target W (ctrlParams3237 A s h QS HB ρ)
  have hV':(M).length V=sc M (searchArea3399 A P q b n T):=by
    unfold searchArea3399;rw [scEq3005 A P,scEq3005 A P];exact hV
  have keep(i off:A.α)(hi:leP A i T)(hne:i≠target)(hoff:ltP A off width):
      (M).bit (rowAddr2965 A base width i off) V↔(M).bit (rowAddr2965 A base width i off) W:=by
    simpa [hne] using hRows i off ((lt_succ_le A C _ _).mpr hi) hoff
  have raw(off:A.α)(hoff:ltP A off width):
      (M).bit (rowAddr2965 A base width target off) V↔
        (off=s∨off=A.add QS h∨(leP A HB off∧
          (WorkRel3404 A P off HB CB ZS base width src W oa ob na nb wa wb∨
           OutRel3407 A P off OB ZS base width src W oldL newL act))) :=by
    rw [hRows target off ((lt_succ_le A C _ _).mpr ht) hoff,controlsExact3237 A P]
    simp only [ne_eq,eq_self_iff_true,not_true_eq_false,true_and,false_and,or_false]
    unfold g
    rw [Arithmetic.dor_eval]
    change (_∨_∨(_∧(feval E (Arithmetic.push off (Arithmetic.push target ρ)) workRule3404∨
      feval E (Arithmetic.push off (Arithmetic.push target ρ)) outRule3407)))↔_
    rw [workRuleExact3404 A P]
    have he:ρ=outParams3407 A HB CB ZS base width src W oa ob na nb wa wb OB oldL newL act:=rfl
    rw [he,outRuleExact3407 A P]
  have hsb:ltP A s HB:=stateOffBelow3245 A P q n T s hs
  have hhb:ltP A (A.add QS h) HB:=inputOffBelow3245 A P q n T h hh
  have hHOB:leP A HB OB:=le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
  have work(off:A.α)(ho:ltP A off OB)(hhb':leP A HB off):
      (M).bit (rowAddr2965 A base width target off) V↔WorkRel3404 A P off HB CB ZS base width src W oa ob na nb wa wb:=by
    rw [raw off (lt_le_trans A C _ _ _ ho (add_ge_left A _ _))]
    have hno:off≠s:=fun he=>lt_not_le A C _ _ hsb (he ▸ hhb')
    have hno':off≠A.add QS h:=fun he=>lt_not_le A C _ _ hhb (he ▸ hhb')
    have noOut:¬OutRel3407 A P off OB ZS base width src W oldL newL act:=fun ho'=>lt_not_le A C _ _ ho (outRelLower3407 A P _ _ _ _ _ _ _ _ _ _ ho')
    simp [hno,hno',hhb',noOut]
  have out(off:A.α)(ho:ltP A off width)(hog:leP A OB off):
      (M).bit (rowAddr2965 A base width target off) V↔OutRel3407 A P off OB ZS base width src W oldL newL act:=by
    rw [raw off ho]
    have hB:leP A HB off:=le_trans A C _ _ _ hHOB hog
    have hno:off≠s:=fun he=>lt_not_le A C _ _ hsb (he ▸ hB)
    have hno':off≠A.add QS h:=fun he=>lt_not_le A C _ _ hhb (he ▸ hB)
    have noWork:¬WorkRel3404 A P off HB CB ZS base width src W oa ob na nb wa wb:=fun h=>lt_not_le A C _ _
      (searchWorkBelow3404 A P q n T base width src W oa ob na nb wa wb off h) hog
    simp [hno,hno',hB,noWork]
  refine ⟨V,hV',⟨hRank,keep⟩,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    change ((M).bit (rowAddr2965 A base width target j) V↔j=s)
    rw [raw j (searchStateBound3404 A P q n T j hj)]
    have hjQ:ltP A j QS:=by change ltP A j (qSize2973 A P q);rw [qSizeSucc3245 A P];exact (lt_succ_le A C _ _).mpr hj
    have hno:j≠A.add QS h:=fun he=>lt_not_le A C _ _ hjQ (he.symm ▸ add_ge_left A QS h)
    have hno':¬leP A HB j:=fun hle=>lt_not_le A C _ _ (stateOffBelow3245 A P q n T j hj) hle
    simp [hno,hno']
  · intro j hj
    change ((M).bit (rowAddr2965 A base width target (A.add QS j)) V↔j=h)
    rw [raw _ (searchInputBound3404 A P q n T j hj)]
    have hsq:ltP A s QS:=by change ltP A s (qSize2973 A P q);rw [qSizeSucc3245 A P];exact (lt_succ_le A C _ _).mpr hs
    have hno:A.add QS j≠s:=fun he=>lt_not_le A C _ _ hsq (he ▸ add_ge_left A QS j)
    have hno':¬leP A HB (A.add QS j):=fun hle=>lt_not_le A C _ _ (inputOffBelow3245 A P q n T j hj) hle
    constructor
    · rintro (he|he|⟨hle,_⟩)
      · exact False.elim (hno he)
      · exact add_cancel_left A C _ _ _ he
      · exact False.elim (hno' hle)
    · intro he;exact Or.inr (Or.inl (congrArg (A.add QS) he))
  · intro j p hj hp
    change ((M).bit (rowAddr2965 A base width target (headOff3404 A HB ZS j p)) V↔p=beta E na nb j)
    rw [work _ (lt_le_trans A C _ _ _ (searchHeadBound3404 A P q n T j p hj hp) (add_ge_left A _ _)) (add_ge_left A _ _)]
    exact workHeadOffset3404 A P HB CB ZS base width src W oa ob na nb wa wb j p rfl hj (by dsimp [ZS];rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hp)
  · intro j p r hj hp hr
    rw [work _ (searchCellBound3404 A P q n T j p r hj hp hr) (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _))]
    exact workCellOffset3404 A P HB CB ZS base width src W oa ob na nb wa wb j p r rfl hj (by dsimp [ZS];rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hp) hr
  · intro j hj
    change ((M).bit (rowAddr2965 A base width target (A.add OB j)) V↔j=newL)
    rw [out _ (searchOutLenBound3404 A P q n T j hj) (add_ge_left A _ _)]
    exact outLenOffset3407 A P OB ZS base width src W oldL newL act j (by dsimp [ZS];rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hj)
  · intro j hj
    change ((M).bit (rowAddr2965 A base width target (A.add OB (A.add ZS j))) V↔_)
    rw [out _ (searchOutBitBound3404 A P q n T j hj) (add_ge_left A _ _)]
    exact outBitOffset3407 A P OB ZS base width src W oldL newL act j
       (by dsimp [ZS];rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hj)
       (by dsimp [ZS];rw [scEq3005 A P];exact (lt_succ_le A C _ _).mpr hl)
#print axioms searchWorkBelow3404
#print axioms packSearchFields3404
end ATG.PAResearch.D3404
