import HeaderUnique3229
import DestDecode3229
namespace ATG.PAResearch.L3237
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
def RankSame3237(R S b i:A.α):Prop:=
  ∀j,ltP A j b→(rankBit3229 A P R b i j↔rankBit3229 A P S b i j)
include P in
theorem sameRankZero3237(R S q b:A.α)(h:RankLocal3229 A P q b R)(h':RankLocal3229 A P q b S):
    RankSame3237 A P R S b A.zero:=by
  intro j hj
  unfold rankBit3229
  rw [zero_mul A C,zero_add A C]
  exact ⟨fun hb=>False.elim (h.2.2.1 j hj hb),fun hb=>False.elim (h'.2.2.1 j hj hb)⟩
include P in
theorem sameRankStep3237(R S q b i:A.α)(h:RankLocal3229 A P q b R)(h':RankLocal3229 A P q b S)
    (hi:ltP A i (A.succ q))(hs:RankSame3237 A P R S b i):
    RankSame3237 A P R S b (A.succ i):=by
  obtain ⟨p,hp,h0,h1,hpre,hpost⟩:=h.2.2.2.2 i hi
  obtain ⟨p',hp',h0',h1',hpre',hpost'⟩:=h'.2.2.2.2 i hi
  have he:p=p':=by
    by_contra hn
    rcases le_total A C p p' with hpp|hpp
    · have hlt:= (strictPA3085 A P _ _).mp ⟨hpp,hn⟩
      exact h0' ((hs p' hp').mp (hpost p' hp' hlt).1)
    · have hlt:= (strictPA3085 A P _ _).mp ⟨hpp,Ne.symm hn⟩
      exact h0 ((hs p hp).mpr (hpost' p hp hlt).1)
  subst p'
  intro j hj
  by_cases hjp:ltP A j p
  · exact (hpre j hj hjp).symm.trans ((hs j hj).trans (hpre' j hj hjp))
  · rcases (le_lt_or_eq A C _ _).mp (not_lt_le A C _ _ hjp) with hpj|he
    · exact ⟨fun hb=>False.elim ((hpost j hj hpj).2 hb),fun hb=>False.elim ((hpost' j hj hpj).2 hb)⟩
    · subst j;exact ⟨fun _=>h1',fun _=>h1⟩

-- Free [i,q,b,R,S]. This actual literal PA formula applies induction to
-- all internally many rank rows of the same legal dimensions.
def sameRankD3237:DFormula:=.imp (dle (.var 0) (.succ (.var 1)))
  (.all (.imp (dlt (.var 0) (.var 3))
    (iff3101 (bitD (.var 4) (rankAddrT3229 (.var 1) (.var 3) (.var 0)))
             (bitD (.var 5) (rankAddrT3229 (.var 1) (.var 3) (.var 0))))))
def sameRankEnv3237(i q b R S:A.α):A.Env
  | 0=>i | 1=>q | 2=>b | 3=>R | _=>S
include P in
theorem sameRankExact3237(R S q b i:A.α):
    feval E (sameRankEnv3237 A i q b R S) sameRankD3237↔
    (leP A i (A.succ q)→ RankSame3237 A P R S b i):=by
  unfold sameRankD3237 RankSame3237
  change (feval E _ (dle _ _)→∀j,feval E (Arithmetic.push j (sameRankEnv3237 A i q b R S)) (dlt _ _)→
      feval E (Arithmetic.push j (sameRankEnv3237 A i q b R S)) (iff3101 _ _))↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  apply forall_congr';intro j
  rw [Arithmetic.dlt_eval E H]
  apply imp_congr Iff.rfl
  unfold iff3101
  rw [Arithmetic.dand_eval]
  change ((feval E _ (bitD _ _)→ feval E _ (bitD _ _))∧(feval E _ (bitD _ _)→ feval E _ (bitD _ _)))↔_
  rw [bitD_internal E H Q,bitD_internal E H Q]
  exact iff_iff_implies_and_implies.symm
include P in
theorem rankCopies3237(R S q b i:A.α)(h:RankLocal3229 A P q b R)(h':RankLocal3229 A P q b S)
    (hi:leP A i (A.succ q)):RankSame3237 A P R S b i:=by
  let ρ:A.Env:=fun j=>if j=0 then q else if j=1 then b else if j=2 then R else S
  have env(k:A.α):Arithmetic.push k ρ=sameRankEnv3237 A k q b R S:=by
    funext j;rcases j with _|_|_|_|j<;>rfl
  have hb:feval E (Arithmetic.push A.zero ρ) sameRankD3237:=by
    apply Eq.mpr (congrArg (fun e:A.Env=>feval E e sameRankD3237) (env A.zero))
    exact (sameRankExact3237 A P _ _ _ _ _).mpr (fun _=>sameRankZero3237 A P R S q b h h')
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k ρ) sameRankD3237):
      feval E (Arithmetic.push (A.succ k) ρ) sameRankD3237:=by
    have hh:=Eq.mp (congrArg (fun e:A.Env=>feval E e sameRankD3237) (env k)) hprev
    apply Eq.mpr (congrArg (fun e:A.Env=>feval E e sameRankD3237) (env (A.succ k)))
    apply (sameRankExact3237 A P _ _ _ _ _).mpr
    intro hk
    have hkl:ltP A k (A.succ q):=(succ_le_lt A C _ _).mp hk
    exact sameRankStep3237 A P R S q b k h h' hkl
      ((sameRankExact3237 A P _ _ _ _ _).mp hh (lt_le A _ _ hkl))
  have hh:=expanded_induction A C sameRankD3237 ρ hb hs i
  have hh':=Eq.mp (congrArg (fun e:A.Env=>feval E e sameRankD3237) (env i)) hh
  exact (sameRankExact3237 A P _ _ _ _ _).mp hh' hi

include P in
theorem staticRankCopies3237(q b q' b' e R S:A.α)
    (h:Static3229 A P q b e R)(h':Static3229 A P q' b' e S):
    q=q'∧b=b'∧∀i,leP A i (A.succ q)→ RankSame3237 A P R S b i:=by
  obtain ⟨eq,eb⟩:=headerWidthUnique3229 A P q b q' b' e R S h h'
  subst q';subst b'
  have hR:=h.1
  have hS:=h'.1
  rw [renameSformula_eval] at hR hS
  exact ⟨rfl,rfl,fun i hi=>rankCopies3237 A P R S q b i
      ((rankExact3229 A P q b R).mp hR) ((rankExact3229 A P q b S).mp hS) hi⟩
include P in
theorem codeDestCopies3237(q b e R S r z z':A.α)
    (h:Static3229 A P q b e R)(h':Static3229 A P q b e S)
    (hr:ltP A r (A.mul q (num M 972)))
    (hd:destRel3229 A P q b e R r z)(hd':destRel3229 A P q b e S r z'):z=z':=by
  have hSame:RankSame3237 A P R S b z':=(staticRankCopies3237 A P q b q b e R S h h').2.2 z' hd'.1
  have h2:destRel3229 A P q b e R r z':=⟨hd'.1,fun j hj=>(hd'.2 j hj).trans (hSame j hj).symm⟩
  obtain ⟨w,_,hw⟩:=(actualCodeDecode3229 A P q b e R r h hr).1
  exact (hw z hd).trans (hw z' h2).symm

#print axioms sameRankZero3237
#print axioms sameRankStep3237
#print axioms sameRankExact3237
#print axioms rankCopies3237
#print axioms staticRankCopies3237
#print axioms codeDestCopies3237
end ATG.PAResearch.L3237
