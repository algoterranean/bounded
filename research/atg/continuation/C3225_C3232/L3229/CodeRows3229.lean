import ClosedWindow3221
namespace ATG.PAResearch.L3229
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def CodeRows3229(q b E R:A.α):Prop:=
  let count:=A.mul q (num M 972)
  (∀r,ltP A r count→∃z,leP A z (A.succ q)∧∀j,ltP A j b→
     ((M).bit (A.add (codeRowI M q b r) j) E↔(M).bit (A.add (A.mul z b) j) R))∧
  (∀r,ltP A r count→∀j,ltP A j (num M 11)→¬((M).bit (actionAtI M q b r j) E∧
    (M).bit (sc M (actionAtI M q b r j)) E))

include P in
theorem codeRows3229(q b E R:A.α)
    (h:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then E else R) (fullCodeFormula .decision)):
    CodeRows3229 A P q b E R:=by
  have hh:=h.2.2.2.2.2
  change (_ ∧ _) at hh
  simp [fullCodeFormula,Eval,evalTerm,all,existsN,free,len,le,lt,bit,
    PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,evalNumeral,push,
    CodeRows3229,codeRowI,actionAtI,sc,fields,tapes,scans,←iff_iff_implies_and_implies,
    add_assoc A C] at hh
  have hs(x y:A.α):ltP A x y↔leP A x y∧x≠y:=(strictPA3085 A P x y).symm
  unfold CodeRows3229
  dsimp only
  constructor
  · intro r hr
    obtain ⟨z,hz,hj⟩:=hh.1 r ((hs _ _).mp hr).1 ((hs _ _).mp hr).2
    refine ⟨z,?_ ,?_⟩
    · change leP A z (A.add q (oneA A)) at hz
      rwa [add_one A C] at hz
    · intro j hj'
      have hk:=hj j ((hs _ _).mp hj').1 ((hs _ _).mp hj').2
      change ((M).bit (A.add (A.add q (oneA A)) (A.add (A.mul r (A.add b (num M 22))) j)) E↔
         (M).bit (A.add (A.mul z b) j) R) at hk
      unfold codeRowI sc
      change ((M).bit (A.add (A.add (A.add q (oneA A)) (A.mul r (A.add b (num M 22)))) j) E↔_) 
      rw [add_assoc A C]
      exact hk
  · intro r hr j hj hp
    have hh':=hh.2 r ((hs _ _).mp hr).1 ((hs _ _).mp hr).2 j ((hs _ _).mp hj).1 ((hs _ _).mp hj).2
    unfold actionAtI codeRowI sc at hp
    exact hh' (by
      have h:=hp.1
      change (M).bit (A.add (A.add (A.add q (oneA A)) (A.mul r (A.add b (num M 22)))) (A.add b (A.mul (num M 2) j))) E at h
      rwa [add_assoc A C] at h)
      (by
        have h:=hp.2
        change (M).bit (A.add (A.add (A.add (A.add q (oneA A)) (A.mul r (A.add b (num M 22)))) (A.add b (A.mul (num M 2) j))) (oneA A)) E at h
        rwa [add_assoc A C (A.add q (oneA A))] at h)
#print axioms codeRows3229
end ATG.PAResearch.L3229
