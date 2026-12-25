import PaperIIIInterpreterStreamTrace
import PaperIPrefixPopulate

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBarePadding ATGPaperIIICNBareTotal ATGPaperIIICNBareLaws
open ATGPaperIIIGenericScanGrant
open ATGPaperIIIInterpreterGrant
open PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixBudget PaperI.PrefixPopulate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

def noLen : NTerm→Prop
  | .length _=>False
  | .add a b | .mul a b=>noLen a ∧ noLen b
  | _=>True

theorem mpow_eq_powM (M : Model) (a : M.Num) (k : Nat) : mpow M a k=powM M a k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [mpow,powM,ih]

theorem eval_noLen_bound (M : Model) (HV : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M)
    (A : M.Num) (hA : M.le (nv M 2) A) (hn : ∀ k,M.le (n k) A) (t : NTerm) (ht : noLen t) :
    M.le (evalTerm M n s t) (mpow M A (termDegree t)) := by
  let F:=basic_facts M HV s
  have h1 : M.le M.one A:=by
    apply le_trans F HV s _ _ _ _ hA
    rw [←ATGPaperIIICNBarePow.nv_one F HV s]
    exact nv_le F 1 2 (by decide)
  induction t with
  | zero=>exact F.B9 _
  | one=>simpa [evalTerm,termDegree,mpow_oneI F HV s] using h1
  | var j=>simpa [evalTerm,termDegree,mpow_oneI F HV s] using hn j
  | length j=>exact False.elim ht
  | add a b ih ih'=>
    simp only [evalTerm,termDegree]
    exact le_trans F HV s _ _ _ (le_trans F HV s _ _ _
      (add_le_add_right F HV s _ _ _ (ih ht.1)) (add_le_add_left F HV s _ _ _ (ih' ht.2)))
      (mpow_sumI F HV s A _ _ hA)
  | mul a b ih ih'=>
    simp only [evalTerm,termDegree,mpow_addI F HV s]
    exact le_trans F HV s _ _ _ (mul_mono F HV s _ _ _ (ih ht.1))
      (mul_mono_left F HV s _ _ _ (ih' ht.2))

def streamTerm : NTerm := mul (numeral 4) (streamSizeE (free 0) (free 1)) 0
def streamDegree : Nat := termDegree streamTerm

theorem streamTerm_noLen : noLen streamTerm := by
  simp [streamTerm,mul,streamSizeE,layerSizeE,gateSizeE,add,free,zero,one,numeral,natTerm,noLen]

theorem streamTerm_eval (M : Model) (s : SEnv M) (g d : M.Num) :
    evalTerm M (pairEnv g d) s streamTerm=streamBlocks M g d := by
  unfold streamTerm streamBlocks
  simp only [mul,evalTerm,numeral,evalNatTerm_generic]
  exact congrArg (M.mul (nv M 4)) ((eval_size M (pairEnv g d) s (free 0) (free 1) 0).2.2)

theorem streamBlocks_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (A g d : M.Num) (hA : M.le (nv M 2) A) (hg : M.le g A) (hd : M.le d A) :
    M.le (streamBlocks M g d) (powM M A streamDegree) := by
  have hn:∀ k,M.le (pairEnv g d k) A:=by
    intro k
    by_cases h:k=0 <;> simp [pairEnv,h,hg,hd]
  have hb:=eval_noLen_bound M HV (pairEnv g d) s A hA hn streamTerm streamTerm_noLen
  rw [streamTerm_eval,mpow_eq_powM] at hb
  exact hb

theorem powM_iter (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (A : M.Num) (k l : Nat) : powM M (powM M A k) l=powM M A (l*k) := by
  let F:=basic_facts M HV s
  induction l with
  | zero=>simp [powM]
  | succ l ih=>
    change M.mul (powM M (powM M A k) l) (powM M A k)=powM M A ((l+1)*k)
    rw [ih,Nat.succ_mul,pow_add F HV s]

theorem streamBlocks_power_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r g d : M.Num) (K : Nat) (hK : 0<K)
    (hg : M.le g (powM M (M.add (suc M r) (suc M r)) K))
    (hd : M.le d (powM M (M.add (suc M r) (suc M r)) K)) :
    M.le (streamBlocks M g d) (powM M (M.add (suc M r) (suc M r)) (streamDegree*K)) := by
  let F:=basic_facts M HV s
  let A:=M.add (suc M r) (suc M r)
  have hOne : M.le M.one (suc M r) := by
    rw [←ATGPaperIIICNBarePow.nv_one F HV s]
    exact suc_le_suc F _ _ (F.B9 _)
  have hTwo : M.le (nv M 2) A := by
    have he:=le_trans F HV s _ _ _ (add_le_add_right F HV s _ _ M.one hOne)
      (add_le_add_left F HV s _ _ (suc M r) hOne)
    rw [←ATGPaperIIICNBarePow.nv_one F HV s,nv_add F] at he
    exact he
  have hA1 : M.le M.one A := by exact le_trans F HV s _ _ _ (by rw [←ATGPaperIIICNBarePow.nv_one F HV s];exact nv_le F 1 2 (by decide)) hTwo
  have hp : M.le (nv M 2) (powM M A K) := by
    have hh:=pow_exponent_mono F HV s A 1 K hA1 (by omega)
    change M.le (M.mul M.one A) (powM M A K) at hh
    rw [one_mul F HV s] at hh
    exact le_trans F HV s _ _ _ hTwo hh
  have hb:=streamBlocks_bound M HV s (powM M A K) g d hp hg hd
  rw [powM_iter M HV s] at hb
  exact hb

theorem B_same_scale_stream (M : Model) (HV : Satisfies M V0.Axiom)
    (p a K : Nat) (hp : 0<p) (hK : 0<K)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (g d r x hr hx : M.Num) (I G E : M.Str)
    (hguard : Eval M (guardEnv r x hr hx) (tripleStr I G E) (pureGuard cnExp p a))
    (hrpos : strict M M.zero r)
    (hg : M.le g (powM M (M.add (suc M r) (suc M r)) K))
    (hd : M.le d (powM M (M.add (suc M r) (suc M r)) K)) :
    ∃ C : Nat,∃ X F Cword W,
      InterpreterStreamTrace M g d (powM M (M.add (suc M x) (suc M x)) C) I G E X F Cword W := by
  let ss:=tripleStr I G E
  let BF:=basic_facts M HV ss
  let D:=streamDegree*K
  obtain ⟨C,hDC,hconst⟩:=padding_constant D p a hp
  have hb:=streamBlocks_power_bound M HV ss r g d K hK hg hd
  obtain ⟨hL,hX,hG⟩:=literal_host_padding BF HV ss r x hr hx (streamBlocks M g d) D C p a hguard hrpos hb hDC hconst
  let n:=guardEnv (streamBlocks M g d) (powM M (M.add (suc M x) (suc M x)) C) hL hX
  have Hns : ∀ ss', Eval M n ss' (pureGuard cnExp p a) :=
    fun ss'=>(pureGuard_string_rebase M n ss ss' p a).mp hG
  exact ⟨C,B_stream_trace M HV p a hB g d I G E n rfl Hns⟩

#print axioms eval_noLen_bound
#print axioms streamTerm_noLen
#print axioms streamTerm_eval
#print axioms streamBlocks_bound
#print axioms powM_iter
#print axioms streamBlocks_power_bound
#print axioms B_same_scale_stream
end ATGPaperIIIInterpreterSchedule
