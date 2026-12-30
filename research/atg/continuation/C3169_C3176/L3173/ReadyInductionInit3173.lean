import ReadyInitGrammar3173
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
local notation "rankW" => embedWord2973 A nativeRankMarked2981

-- Actual assignment-index induction predicate, free
-- [k,p,init,budget,n,T,F,code,rank].
-- For each k<p store represented origin and full computation W,
-- bounded origin≤init+budget*k and exact old parser-entry ready.
-- Bound witness variables [W,origin,k,p,init,budget,n,T,F,code,rank].
def readyIndMap3173:TS
  | 0=>.add (.var 3) (.var 2)
  | 1=>.var 1
  | 2=>.var 0
  | 3=>.var 6
  | 4=>.var 7
  | 5=>.var 8
  | 6=>.var 9
  | _=>.var 10
def readyIndD3173:DFormula:=
  .imp (dlt (.var 0) (.var 9))
    (.ex (.ex (dand (dle (.var 1) (.add (.var 4) (.mul (.var 5) (.var 2)))) (substF readyIndMap3173 readyInitD3173))))
def indEnv3173(k p init budget n T F code rank limit:A.α):A.Env:=
  Arithmetic.push k (Arithmetic.push p (Arithmetic.push init (Arithmetic.push budget (Arithmetic.push n
    (Arithmetic.push T (Arithmetic.push F (Arithmetic.push code (Arithmetic.push rank (fun _=>limit)))))))))
include P in
theorem readyIndExact3173(k p init budget n T F limit:A.α):
    feval E (indEnv3173 A k p init budget n T F codeW rankW limit) readyIndD3173↔
      (ltP A k limit→∃origin W,leP A origin (A.add init (A.mul budget k))∧ReadyInit3173 A P (A.add p k) origin W n T F):=by
  unfold readyIndD3173
  change (feval E _ (dlt _ _)→∃origin W,feval E _ (dand _ _))↔_
  rw [Arithmetic.dlt_eval E H]
  apply imp_congr Iff.rfl
  apply exists_congr;intro origin;apply exists_congr;intro W
  rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.substF_eval]
  have hm:Arithmetic.envT E (Arithmetic.push W (Arithmetic.push origin (indEnv3173 A k p init budget n T F codeW rankW limit))) readyIndMap3173=
      readyEnv3157 A (A.add p k) origin W n T F codeW rankW:=by
    funext j;rcases j with _|_|_|_|_|_|_|j <;> rfl
  rw [hm,readyInitExact3173 A P]
  rfl

-- Genuine internal induction on the actual literal Ready predicate,
-- including computational prefix and actual entry row. The successor
-- premise is now precisely the checked semantic advance lemma shape,
-- not an abstract predicate with assumed induction.
include P in
theorem boundedReadyInduction3173(p init budget n T F limit:A.α)
    (hbase:∃W,ReadyInit3173 A P p init W n T F)
    (hstep:∀k origin W,ltP A (A.succ k) limit→
      leP A origin (A.add init (A.mul budget k))→ReadyInit3173 A P (A.add p k) origin W n T F→
      ∃origin' W',leP A origin' (A.add init (A.mul budget (A.succ k)))∧
        ReadyInit3173 A P (A.add p (A.succ k)) origin' W' n T F):
    ∀k,ltP A k limit→∃origin W,leP A origin (A.add init (A.mul budget k))∧ReadyInit3173 A P (A.add p k) origin W n T F:=by
  have hb:feval E (indEnv3173 A A.zero p init budget n T F codeW rankW limit) readyIndD3173:=by
    apply (readyIndExact3173 A P _ _ _ _ _ _ _ _).mpr
    intro _
    obtain ⟨W,hw⟩:=hbase
    rw [(C).mul0,(C).add0,(C).add0]
    exact ⟨init,W,le_refl A C _,hw⟩
  have hs(k:A.α)(hk:feval E (indEnv3173 A k p init budget n T F codeW rankW limit) readyIndD3173):
      feval E (indEnv3173 A (A.succ k) p init budget n T F codeW rankW limit) readyIndD3173:=by
    apply (readyIndExact3173 A P _ _ _ _ _ _ _ _).mpr
    intro hlt
    obtain ⟨origin,W,ho,hw⟩:=(readyIndExact3173 A P _ _ _ _ _ _ _ _).mp hk (lt_trans A C _ _ _ (lt_self_succ A C _) hlt)
    exact hstep k origin W hlt ho hw
  intro k hk
  have hh:=expanded_induction A C readyIndD3173 (Arithmetic.push p (Arithmetic.push init (Arithmetic.push budget
    (Arithmetic.push n (Arithmetic.push T (Arithmetic.push F (Arithmetic.push codeW (Arithmetic.push rankW (fun _=>limit))))))))) hb hs k
  exact (readyIndExact3173 A P _ _ _ _ _ _ _ _).mp hh hk

#print axioms readyIndExact3173
#print axioms boundedReadyInduction3173
end ATG.PAResearch.L2781
