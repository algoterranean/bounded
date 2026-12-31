import SearchBody3379
import PrefixInduct3253
namespace ATG.PAResearch.ROOT3399
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.NativeBinder3189 ATG.PAResearch.Z3379 ATG.PAResearch.L3253
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

def searchPrefixFormula3399:Formula :=
  let area:=add dynRankSize (mul (succ dynT) (dynRowSize .search))
  .and (staticFormula .search)
    ((PaperI.NativeFormula.and (eq (len 2) (succ dynN))
    (PaperI.NativeFormula.and (bit dynN 2)
      (PaperI.NativeFormula.and (eq (len 1) (succ area))
        (PaperI.NativeFormula.and (bit area 1)
          (PaperI.NativeFormula.and (dynInitial .search)
            (PaperI.NativeFormula.and (all (free 4) (dynShape .search))
              (all (free 4) fun j=>imp (lt j (free 4)) (dynStep .search j)))))))) 0)

noncomputable def searchArea3399(q b n T:A.α):A.α :=
  (M).add ((M).mul ((M).add q (num M 2)) b) ((M).mul (sc M T) (sRowSize M q n T))

structure SearchPrefix3399(q b n T k e W F:A.α):Prop where
  static : Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (staticFormula .search)
  lenF : (M).length F=sc M n
  markF : (M).bit n F
  lenW : (M).length W=sc M (searchArea3399 A P q b n T)
  markW : (M).bit (searchArea3399 A P q b n T) W
  init : Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .search 0)
  shape : ∀ i, leP A i k→sShape M q b n T i W
  step : ∀ i, ltP A i k→sStep M q b n T i e W F

include P in
theorem searchPrefixExact3399(q b n T k e W F:A.α):
    Eval M (stepEnvI M q b n T k A.zero) (stringsI M e W F) searchPrefixFormula3399↔
    SearchPrefix3399 A P q b n T k e W F:=by
  unfold searchPrefixFormula3399
  let area:=searchArea3399 A P q b n T
  change (Eval M (stepEnvI M q b n T k A.zero) (stringsI M e W F) (staticFormula .search)∧
    ((M).length F=sc M n∧(M).bit n F∧(M).length W=sc M area∧(M).bit area W∧
      Eval M (stepEnvI M q b n T k A.zero) (stringsI M e W F) (dynInitial .search 0)∧
      (∀i,leP A i k→Eval M (push i (stepEnvI M q b n T k A.zero)) (stringsI M e W F)
        (dynShape .search (fun e=>.var (e-1)) 1))∧
      (∀i,leP A i k→ltI M i k→Eval M (push i (stepEnvI M q b n T k A.zero)) (stringsI M e W F)
        (dynStep .search (fun e=>.var (e-1)) 1))))↔_
  have stat:Eval M (stepEnvI M q b n T k A.zero) (stringsI M e W F) (staticFormula .search)↔
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (staticFormula .search):=by
    exact formula_local _ (staticFormula_scoped .search)
      (by intro j hj;interval_cases j<;>rfl)
      (by intro j hj;interval_cases j<;>rfl)
  have init:Eval M (stepEnvI M q b n T k A.zero) (stringsI M e W F) (dynInitial .search 0)↔
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .search 0):=by rfl
  have shape(i:A.α):Eval M (push i (stepEnvI M q b n T k A.zero)) (stringsI M e W F)
        (dynShape .search (fun e=>.var (e-1)) 1)↔sShape M q b n T i W:=by
    rw [←bindSearchShape,formulaRename3189]
    have he:(push i (stepEnvI M q b n T k A.zero))∘bindRow3189=stepEnvI M q b n T i A.zero:=by
      funext j;rcases j with _|_|_|_|_|j<;>rfl
    rw [he]
    exact searchShape_exact M q b n T i e W F (C).add0 (add_assoc A C)
  have step(i:A.α):Eval M (push i (stepEnvI M q b n T k A.zero)) (stringsI M e W F)
        (dynStep .search (fun e=>.var (e-1)) 1)↔sStep M q b n T i e W F:=by
    rw [←bindSearchStep,formulaRename3189]
    have he:(push i (stepEnvI M q b n T k A.zero))∘bindRow3189=stepEnvI M q b n T i A.zero:=by
      funext j;rcases j with _|_|_|_|_|j<;>rfl
    rw [he]
    exact searchStep_exact M q b n T i e W F
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    exact ⟨stat.mp h0,h1,h2,h3,h4,init.mp h5,fun i hi=>(shape i).mp (h6 i hi),
      fun i hi=>(step i).mp (h7 i (lt_le A _ _ hi) ((strictPA3085 A P _ _).mpr hi))⟩
  · intro h
    exact ⟨stat.mpr h.static,h.lenF,h.markF,h.lenW,h.markW,init.mpr h.init,
      fun i hi=>(shape i).mpr (h.shape i hi),
      fun i _ hi=>(step i).mpr (h.step i ((strictPA3085 A P _ _).mp hi))⟩

include P in
theorem searchPrefixFull3399(q b n T e W F:A.α)(h:SearchPrefix3399 A P q b n T T e W F):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search):=by
  refine ⟨h.static, (searchBody_exact A P q b n T e W F).mpr ?_⟩
  exact ⟨h.lenF,h.markF,h.lenW,h.markW,h.init,h.shape,h.step⟩

def searchPrefixD3399:DFormula:=.imp (dle (.var 0) (.var 4))
  (.ex (trueChecker3157 searchPrefixFormula3399 prefixNMap3253 prefixSMap3253))

include P in
theorem searchPrefixDExact3399(k q b n T e F:A.α):
    feval E (prefixEnv3253 A k q b n T e F) searchPrefixD3399↔
      (leP A k T→∃W,SearchPrefix3399 A P q b n T k e W F):=by
  unfold searchPrefixD3399
  change (feval E _ (dle _ _)→∃W,feval E (Arithmetic.push W (prefixEnv3253 A k q b n T e F))
    (trueChecker3157 _ _ _))↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  apply exists_congr;intro W
  rw [trueCheckerExact3157 A P]
  have hn:Arithmetic.envT E (Arithmetic.push W (prefixEnv3253 A k q b n T e F)) prefixNMap3253=
      stepEnvI M q b n T k A.zero:=by funext j;rcases j with _|_|_|_|_|j<;>rfl
  have hs:Arithmetic.envT E (Arithmetic.push W (prefixEnv3253 A k q b n T e F)) prefixSMap3253=
      stringsI M e W F:=by funext j;rcases j with _|_|j<;>rfl
  rw [hn,hs]
  exact searchPrefixExact3399 A P q b n T k e W F

-- Actual PA induction plumbing. Initial packing and one-step search grid
-- construction are precisely explicit remaining hypotheses.
include P in
theorem searchPrefixTotal3399(q b n T e F:A.α)
    (start:∃ W,SearchPrefix3399 A P q b n T A.zero e W F)
    (advance:∀ k W,ltP A k T→SearchPrefix3399 A P q b n T k e W F→
      ∃V,SearchPrefix3399 A P q b n T (A.succ k) e V F):
    ∃W,SearchPrefix3399 A P q b n T T e W F:=by
  let ρ:A.Env:=fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then e else F
  have env(k:A.α):Arithmetic.push k ρ=prefixEnv3253 A k q b n T e F:=by
    funext j;rcases j with _|_|_|_|_|_|j<;>rfl
  have hb:feval E (Arithmetic.push A.zero ρ) searchPrefixD3399:=by
    apply Eq.mpr (congrArg (fun e:A.Env=>feval E e searchPrefixD3399) (env A.zero))
    exact (searchPrefixDExact3399 A P _ _ _ _ _ _ _).mpr (fun _=>start)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k ρ) searchPrefixD3399):
    feval E (Arithmetic.push (A.succ k) ρ) searchPrefixD3399:=by
    have hprev':=Eq.mp (congrArg (fun e:A.Env=>feval E e searchPrefixD3399) (env k)) hprev
    apply Eq.mpr (congrArg (fun e:A.Env=>feval E e searchPrefixD3399) (env (A.succ k)))
    apply (searchPrefixDExact3399 A P _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k T:=(succ_le_lt A C _ _).mp hk
    obtain ⟨W,hW⟩:=(searchPrefixDExact3399 A P _ _ _ _ _ _ _).mp hprev' (lt_le A _ _ hlt)
    exact advance k W hlt hW
  have hh:=expanded_induction A C searchPrefixD3399 ρ hb hs T
  have hh':=Eq.mp (congrArg (fun e:A.Env=>feval E e searchPrefixD3399) (env T)) hh
  exact (searchPrefixDExact3399 A P _ _ _ _ _ _ _).mp hh' (le_refl A C _)

#print axioms searchPrefixExact3399
#print axioms searchPrefixFull3399
#print axioms searchPrefixDExact3399
#print axioms searchPrefixTotal3399
end ATG.PAResearch.ROOT3399
