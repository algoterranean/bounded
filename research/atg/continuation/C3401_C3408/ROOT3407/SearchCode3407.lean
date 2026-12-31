import OutStep3407
import CodeRows3229
import ReadScan3237
import Moves3237
import ActionDecode3229
namespace ATG.PAResearch.ROOT3407
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.L3229 ATG.PAResearch.L3237
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def SearchCodeRows3407(q b E R:A.α):Prop:=
  let count:=A.mul q (num M 36)
  (∀r,ltP A r count→∃z,leP A z (A.succ q)∧∀j,ltP A j b→
     ((M).bit (A.add (sCodeRow M q b r) j) E↔(M).bit (A.add (A.mul z b) j) R))∧
  (∀r,ltP A r count→∀j,ltP A j (num M 6)→¬((M).bit (sAction M q b r j) E∧
    (M).bit (sc M (sAction M q b r j)) E))

include P in
theorem searchCodeRows3407(q b E R:A.α)
    (h:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then E else R) (fullCodeFormula .search)):
    SearchCodeRows3407 A P q b E R:=by
  have hh:=h.2.2.2.2.2
  change (_ ∧ _) at hh
  simp [fullCodeFormula,Eval,evalTerm,all,existsN,free,len,le,lt,bit,
    PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,evalNumeral,push,
    SearchCodeRows3407,sCodeRow,sAction,sc,fields,tapes,scans,←iff_iff_implies_and_implies,
    add_assoc A C] at hh
  have hs(x y:A.α):ltP A x y↔leP A x y∧x≠y:=(strictPA3085 A P x y).symm
  unfold SearchCodeRows3407
  dsimp only
  constructor
  · intro r hr
    obtain ⟨z,hz,hj⟩:=hh.1 r ((hs _ _).mp hr).1 ((hs _ _).mp hr).2
    refine ⟨z,?_ ,?_⟩
    · change leP A z (A.add q (oneA A)) at hz
      rwa [add_one A C] at hz
    · intro j hj'
      have hk:=hj j ((hs _ _).mp hj').1 ((hs _ _).mp hj').2
      change ((M).bit (A.add (A.add q (oneA A)) (A.add (A.mul r (A.add b (num M 12))) j)) E↔
         (M).bit (A.add (A.mul z b) j) R) at hk
      unfold sCodeRow sc
      change ((M).bit (A.add (A.add (A.add q (oneA A)) (A.mul r (A.add b (num M 12)))) j) E↔_) 
      rw [add_assoc A C]
      exact hk
  · intro r hr j hj hp
    have hh':=hh.2 r ((hs _ _).mp hr).1 ((hs _ _).mp hr).2 j ((hs _ _).mp hj).1 ((hs _ _).mp hj).2
    unfold sAction sCodeRow sc at hp
    exact hh' (by
      have h:=hp.1
      change (M).bit (A.add (A.add (A.add q (oneA A)) (A.mul r (A.add b (num M 12)))) (A.add b (A.mul (num M 2) j))) E at h
      rwa [add_assoc A C] at h)
      (by
        have h:=hp.2
        change (M).bit (A.add (A.add (A.add (A.add q (oneA A)) (A.mul r (A.add b (num M 12)))) (A.add b (A.mul (num M 2) j))) (oneA A)) E at h
        rwa [add_assoc A C (A.add q (oneA A))] at h)
include P in
theorem searchActionDecode3407(q b e W r j:A.α)(h:SearchCodeRows3407 A P q b e W)
    (hr:ltP A r (A.mul q (num M 36)))(hj:ltP A j (num M 6)):
    ∃v,leP A v (num M 2)∧pairAtI M e (sAction M q b r j) v∧
      ∀w,pairAtI M e (sAction M q b r j) w→w=v:=
  pairDecode3229 A P e _ (h.2 r hr j hj)
#print axioms searchCodeRows3407
#print axioms searchActionDecode3407
end ATG.PAResearch.ROOT3407
