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

-- Literal arbitrary rank/header, without fixed standard q,b.
def RankLocal3229(q b R:A.α):Prop:=
  leP A (A.mul (A.succ (A.succ q)) b) ((M).length R)∧leP A (oneA A) b∧
  (∀j,ltP A j b→¬(M).bit j R)∧(M).bit (A.mul (A.succ q) b) R∧
  ∀i,ltP A i (A.succ q)→∃p,ltP A p b∧
    ¬(M).bit (A.add (A.mul i b) p) R∧(M).bit (A.add (A.mul (A.succ i) b) p) R∧
    (∀j,ltP A j b→ltP A j p→((M).bit (A.add (A.mul i b) j) R↔(M).bit (A.add (A.mul (A.succ i) b) j) R))∧
    ∀j,ltP A j b→ltP A p j→(M).bit (A.add (A.mul i b) j) R∧¬(M).bit (A.add (A.mul (A.succ i) b) j) R
include P in
theorem rankExact3229(q b R:A.α):
    Eval M (fun i=>if i=0 then q else b) (fun _=>R) rankFormula↔RankLocal3229 A P q b R:=by
  simp [rankFormula,RankLocal3229,Eval,evalTerm,rankAddr,
    all,existsN,free,len,le,lt,bit,PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,
    numeral,evalNumeral,push,←iff_iff_implies_and_implies,sc,
    show ∀x:A.α,A.add x (oneA A)=A.succ x from add_one A C,
    and_imp]
  change (leP A (A.mul (A.add (A.add q (oneA A)) (oneA A)) b) ((M).length R)∧
      leP A (oneA A) b∧(∀j,leP A j b→j≠b→¬(M).bit j R)∧
      (M).bit (A.add (A.mul (A.add q (oneA A)) b) A.zero) R∧
      ∀i,leP A i (A.add q (oneA A))→i≠A.add q (oneA A)→∃p,leP A p b∧
        (leP A p b∧p≠b)∧¬(M).bit (A.add (A.mul i b) p) R∧(M).bit (A.add (A.mul (A.add i (oneA A)) b) p) R∧
        (∀j,leP A j b→leP A j p→j≠p→((M).bit (A.add (A.mul i b) j) R↔(M).bit (A.add (A.mul (A.add i (oneA A)) b) j) R))∧
        ∀j,leP A j b→leP A p j→p≠j→leP A j b→j≠b→(M).bit (A.add (A.mul i b) j) R∧¬(M).bit (A.add (A.mul (A.add i (oneA A)) b) j) R)↔_
  simp only [add_one A C,(C).add0]
  have hs(x y:A.α):ltP A x y↔leP A x y∧x≠y:=(strictPA3085 A P x y).symm
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr
  · constructor
    · exact fun h j hj=>h j ((hs j b).mp hj).1 ((hs j b).mp hj).2
    · exact fun h j hj hne=>h j ((hs j b).mpr ⟨hj,hne⟩)
  apply and_congr Iff.rfl
  constructor
  · intro h i hi
    obtain ⟨p,_,hp,h0,h1,hpre,hpost⟩:=h i ((hs _ _).mp hi).1 ((hs _ _).mp hi).2
    exact ⟨p,(hs _ _).mpr hp,h0,h1,
      fun j hj hjp=>hpre j (lt_le A _ _ hj) ((hs _ _).mp hjp).1 ((hs _ _).mp hjp).2,
      fun j hj hpj=>hpost j (lt_le A _ _ hj) ((hs _ _).mp hpj).1 ((hs _ _).mp hpj).2 ((hs _ _).mp hj).1 ((hs _ _).mp hj).2⟩
  · intro h i hi hne
    obtain ⟨p,hp,h0,h1,hpre,hpost⟩:=h i ((hs _ _).mpr ⟨hi,hne⟩)
    refine ⟨p,lt_le A _ _ hp,(hs _ _).mp hp,h0,h1,?_,?_⟩
    · intro j _ hjp hn
      have hh:ltP A j p:=(hs _ _).mpr ⟨hjp,hn⟩
      exact hpre j (lt_trans A C _ _ _ hh hp) hh
    · intro j _ hpj hne' hj hn
      exact hpost j ((hs _ _).mpr ⟨hj,hn⟩) ((hs _ _).mpr ⟨hpj,hne'⟩)
#print axioms rankExact3229
end ATG.PAResearch.L3229
