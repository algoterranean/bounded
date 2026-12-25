import PaperIIINativeEvalValid
import PaperIIIInterpreterScaleMCVP

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBarePadding ATGPaperIIICNBareTotal ATGPaperIIICNBareLaws
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector ATGPaperIIINativeSelectorEdge ATGPaperIIINativeWidth ATGPaperIIINativeRawWidth
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeRailBound ATGPaperIIINativeStaticChecker
open ATGPaperIIIInterpreterGrant ATG.GuardedResourcePrograms ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixBudget PaperI.PrefixInternal PaperI.PrefixPopulate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def sumE : List E→E
  | []=>zero
  | e::es=>add e (sumE es)
def rawWidthE (q n T : E) := sumE
  [succ q,succ n,T,numeral 3,add (add q (numeral 2)) (succ n),hCol q n T one T,
    succ (cCol q n T one T),add (cOut q n T) T,add (cOut q n T) (add (succ T) T)]
def fullWidthE (B : E) := succ (pairE (selectorKey B B B B B B B B) (succ (pairE B B)))
def widthTerm : NTerm := fullWidthE (rawWidthE (free 0) (free 1) (free 2)) 0
def depthTerm : NTerm := mul (succ (free 2)) (numeral 2) 0
def nativeDegree : Nat := max (termDegree widthTerm) (termDegree depthTerm)

def WidthNums (q n T : M.Num) : NEnv M := fun i=>if i=0 then q else if i=1 then n else T

theorem sumE_eval (M : Model) (n : NEnv M) (s : SEnv M) (b : Nat) (L : List E) :
    evalTerm M n s (sumE L b)=ATGPaperIIINativeRawWidth.sumM M (L.map fun e=>evalTerm M n s (e b)) := by
  induction L with
  | nil=>rfl
  | cons e es ih=>simp [sumE,ATGPaperIIINativeRawWidth.sumM,add,evalTerm,ih]

theorem widthTerm_eval (M : Model) (s : SEnv M) (q n T : M.Num) :
    evalTerm M (WidthNums q n T) s widthTerm=fullWidth M (rawWidth M q n T) := by
  unfold widthTerm fullWidthE
  simp only [succ,add,one,evalTerm,pairE,pairT_model,selectorKey]
  have he : evalTerm M (WidthNums q n T) s (rawWidthE (free 0) (free 1) (free 2) 0)=rawWidth M q n T := by
    simp only [rawWidth,rawBounds,rawWidthE,sumE_eval,List.map_cons,List.map_nil,free,succ,add,one,numeral,mul,
      hCol,cHead,cCell,cCol,cOut,evalTerm,evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv,
      WidthNums,Nat.reduceAdd,Nat.one_ne_zero,if_true,if_false,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
      inCol,headCol,cellCol,cellBaseM,outLenCol,outBitCol,outBaseM,headBaseM,ATGPaperIIIV0Arith.suc]
  rw [he]
  rfl

theorem depthTerm_eval (M : Model) (s : SEnv M) (q n T : M.Num) :
    evalTerm M (WidthNums q n T) s depthTerm=evenM M (suc M T) := rfl

theorem widthTerm_noLen : noLen widthTerm := by
  simp [widthTerm,fullWidthE,rawWidthE,sumE,selectorKey,pairE,pairT,add,mul,succ,one,zero,numeral,natTerm,free,
    hCol,cHead,cCell,cCol,cOut,noLen]
theorem depthTerm_noLen : noLen depthTerm := by
  simp [depthTerm,mul,add,succ,one,numeral,natTerm,free,noLen]

theorem nativeDegree_pos : 0<nativeDegree := by
  have H:=termDegree_pos widthTerm
  unfold nativeDegree
  omega

theorem native_dimensions_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (A q n T : M.Num) (hA : M.le (nv M 2) A) (hq : M.le q A) (hn : M.le n A) (hT : M.le T A) :
    M.le (fullWidth M (rawWidth M q n T)) (powM M A nativeDegree) ∧
    M.le (evenM M (suc M T)) (powM M A nativeDegree) := by
  let BF:=basic_facts M HV s
  have hns:∀ i,M.le (WidthNums q n T i) A:=by
    intro i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [WidthNums,h0,h1,hq,hn,hT]
  have hOne:M.le M.one A := le_trans BF HV s _ _ _ (by
    rw [←ATGPaperIIICNBarePow.nv_one BF HV s];exact nv_le BF 1 2 (by decide)) hA
  have hw:=eval_noLen_bound M HV (WidthNums q n T) s A hA hns widthTerm widthTerm_noLen
  have hd:=eval_noLen_bound M HV (WidthNums q n T) s A hA hns depthTerm depthTerm_noLen
  rw [widthTerm_eval,mpow_eq_powM] at hw
  rw [depthTerm_eval,mpow_eq_powM] at hd
  exact ⟨le_trans BF HV s _ _ _ hw (pow_exponent_mono BF HV s A _ _ hOne (Nat.le_max_left _ _)),
    le_trans BF HV s _ _ _ hd (pow_exponent_mono BF HV s A _ _ hOne (Nat.le_max_right _ _))⟩

theorem native_dimensions_power_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r q n T : M.Num) (K : Nat) (hK:0<K)
    (hq : M.le q (powM M (M.add (suc M r) (suc M r)) K))
    (hn : M.le n (powM M (M.add (suc M r) (suc M r)) K))
    (hT : M.le T (powM M (M.add (suc M r) (suc M r)) K)) :
    M.le (fullWidth M (rawWidth M q n T)) (powM M (M.add (suc M r) (suc M r)) (nativeDegree*K)) ∧
    M.le (evenM M (suc M T)) (powM M (M.add (suc M r) (suc M r)) (nativeDegree*K)) := by
  let BF:=basic_facts M HV s
  let A:=M.add (suc M r) (suc M r)
  have hOne : M.le M.one (suc M r) := by
    rw [←ATGPaperIIICNBarePow.nv_one BF HV s]
    exact suc_le_suc BF _ _ (BF.B9 _)
  have hTwo : M.le (nv M 2) A := by
    have he:=le_trans BF HV s _ _ _ (add_le_add_right BF HV s _ _ M.one hOne)
      (add_le_add_left BF HV s _ _ (suc M r) hOne)
    rw [←ATGPaperIIICNBarePow.nv_one BF HV s,nv_add BF] at he
    exact he
  have hA1:M.le M.one A := le_trans BF HV s _ _ _ (by
    rw [←ATGPaperIIICNBarePow.nv_one BF HV s];exact nv_le BF 1 2 (by decide)) hTwo
  have hp : M.le (nv M 2) (powM M A K) := by
    have hh:=pow_exponent_mono BF HV s A 1 K hA1 (by omega)
    change M.le (M.mul M.one A) (powM M A K) at hh
    rw [one_mul BF HV s] at hh
    exact le_trans BF HV s _ _ _ hTwo hh
  have H:=native_dimensions_bound M HV s (powM M A K) q n T hp hq hn hT
  rw [powM_iter M HV s] at H
  exact H

theorem B_nativeEvalAt_bounded (M : Model) (HV : Satisfies M V0.Axiom)
    (p a K : Nat) (hp:0<p) (hK:0<K)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (C : Code) (n T r x hr hx : M.Num) (ss : SEnv M)
    (hguard : Eval M (guardEnv r x hr hx) ss (pureGuard cnExp p a)) (hrpos : strict M M.zero r)
    (hq : M.le (nv M C.q) (powM M (M.add (suc M r) (suc M r)) K))
    (hn : M.le n (powM M (M.add (suc M r) (suc M r)) K))
    (hT : M.le T (powM M (M.add (suc M r) (suc M r)) K)) :
    NativeEvalAt M C n T := by
  intro E G I
  obtain ⟨hg,hd⟩:=native_dimensions_power_bound M HV ss r (nv M C.q) n T K hK hq hn hT
  exact B_same_scale_mcvp M HV p a (nativeDegree*K) hp (Nat.mul_pos nativeDegree_pos hK) hB
    _ _ r x hr hx I G E ((ATGPaperIIIGenericScanGrant.pureGuard_string_rebase M _ ss _ p a).mp hguard)
    hrpos hg hd

theorem B_native_valid_bounded (M : Model) (HV : Satisfies M V0.Axiom)
    (p a K : Nat) (hp:0<p) (hK:0<K)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (C : Code) (E0 : Bits) (hC : parseMarked .search E0=some C)
    (E F : M.Str) (hE : FixedBits M E E0) (hLen : M.length E=nv M E0.length)
    (n T r x hr hx : M.Num) (ss : SEnv M)
    (hguard : Eval M (guardEnv r x hr hx) ss (pureGuard cnExp p a)) (hrpos : strict M M.zero r)
    (hq : M.le (nv M C.q) (powM M (M.add (suc M r) (suc M r)) K))
    (hn : M.le n (powM M (M.add (suc M r) (suc M r)) K))
    (hT : M.le T (powM M (M.add (suc M r) (suc M r)) K))
    (hFlen : M.length F=suc M n) (hFmark : M.bit n F) :
    ∃ W,Eval M (env (nv M C.q) (nv M (width C.q)) n T) (strings E W F) (validNativeTraceFormula .search) :=
  native_valid_at M HV C E0 hC E F hE hLen n T hFlen hFmark
    (B_nativeEvalAt_bounded M HV p a K hp hK hB C n T r x hr hx ss hguard hrpos hq hn hT)

#print axioms widthTerm_eval
#print axioms widthTerm_noLen
#print axioms native_dimensions_bound
#print axioms native_dimensions_power_bound
#print axioms B_nativeEvalAt_bounded
#print axioms B_native_valid_bounded
end ATGPaperIIIInterpreterSchedule
