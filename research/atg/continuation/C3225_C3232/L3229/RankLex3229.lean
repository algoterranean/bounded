import Static3229
import PrefixGrammar3157
namespace ATG.PAResearch.L3229
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
def rankBit3229(R b i j:A.α):Prop:=(M).bit (A.add (A.mul i b) j) R
def rankLex3229(R b i k:A.α):Prop:=
  ∃p,ltP A p b∧¬rankBit3229 A P R b i p∧rankBit3229 A P R b k p∧
    ∀j,ltP A j p→(rankBit3229 A P R b i j↔rankBit3229 A P R b k j)
include P in
theorem rankAdjacent3229(R q b i:A.α)(h:RankLocal3229 A P q b R)(hi:ltP A i (A.succ q)):
    rankLex3229 A P R b i (A.succ i):=by
  obtain ⟨p,hp,h0,h1,hpre,_⟩:=h.2.2.2.2 i hi
  exact ⟨p,hp,h0,h1,fun j hj=>hpre j (lt_trans A C _ _ _ hj hp) hj⟩
include P in
theorem rankLexTrans3229(R b i j k:A.α)
    (h:rankLex3229 A P R b i j)(h':rankLex3229 A P R b j k):
    rankLex3229 A P R b i k:=by
  obtain ⟨p,hp,h0,h1,hpre⟩:=h
  obtain ⟨r,hr,h0',h1',hpre'⟩:=h'
  by_cases hpr:ltP A p r
  · exact ⟨p,hp,h0,(hpre' p hpr).mp h1,fun x hx=>(hpre x hx).trans (hpre' x (lt_trans A C _ _ _ hx hpr))⟩
  · have hrp:ltP A r p:=((le_lt_or_eq A C _ _).mp (not_lt_le A C _ _ hpr)).resolve_right
      (fun he=>by rw [he] at h0'; exact h0' h1)
    exact ⟨r,hr,fun hb=>h0' ((hpre r hrp).mp hb),h1',fun x hx=>(hpre x (lt_trans A C _ _ _ hx hrp)).trans (hpre' x hx)⟩

-- Free [i,k,b,R]. Internal existential pivot and literal prefix-bit comparison.
def rankAddrT3229(i b j:PATerm):PATerm:=.add (.mul i b) j
def lexD3229:DFormula:=.ex (dand (dlt (.var 0) (.var 3))
  (dand (.neg (bitD (.var 4) (rankAddrT3229 (.var 1) (.var 3) (.var 0))))
    (dand (bitD (.var 4) (rankAddrT3229 (.var 2) (.var 3) (.var 0)))
      (.all (.imp (dlt (.var 0) (.var 1))
        (iff3101 (bitD (.var 5) (rankAddrT3229 (.var 2) (.var 4) (.var 0)))
                 (bitD (.var 5) (rankAddrT3229 (.var 3) (.var 4) (.var 0)))))))))
def lexEnv3229(i k b R:A.α):A.Env
  | 0=>i | 1=>k | 2=>b | _=>R
include P in
theorem lexExact3229(R b i k:A.α):
    feval E (lexEnv3229 A i k b R) lexD3229↔rankLex3229 A P R b i k:=by
  unfold lexD3229 rankLex3229
  change (∃p,feval E (Arithmetic.push p (lexEnv3229 A i k b R)) (dand _ _))↔_
  apply exists_congr;intro p
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
  apply and_congr Iff.rfl
  apply and_congr
  · change (¬feval E _ (bitD _ _))↔_
    rw [bitD_internal E H Q];rfl
  apply and_congr
  · rw [bitD_internal E H Q];rfl
  change (∀j,feval E (Arithmetic.push j (Arithmetic.push p (lexEnv3229 A i k b R))) (dlt _ _)→
    feval E (Arithmetic.push j (Arithmetic.push p (lexEnv3229 A i k b R))) (iff3101 _ _))↔_
  apply forall_congr';intro j
  rw [Arithmetic.dlt_eval E H]
  apply imp_congr Iff.rfl
  unfold iff3101
  rw [Arithmetic.dand_eval]
  change ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧(feval E _ (bitD _ _)→feval E _ (bitD _ _)))↔_
  rw [bitD_internal E H Q,bitD_internal E H Q]
  exact iff_iff_implies_and_implies.symm
#print axioms rankAdjacent3229
#print axioms rankLexTrans3229
#print axioms lexExact3229
end ATG.PAResearch.L3229
