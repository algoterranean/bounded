import PaperIISourceNativeRecStep
import Mathlib.Tactic.Linarith
set_option maxHeartbeats 500000
namespace ATG.PaperII.SourceRecursionPlan
open PaperI.Native PCMKernelClosure PCMRecordFields
open SourceNativeEnv SourceNativeArithmetic SourceNativeRecStep
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVAxiomSchemas
noncomputable section

def stateWord {k:Nat}{arg:Fin k→Ty}(i:Nat)(x:Env arg)(z:Car .str):Word:=
  pairRaw (encodeCar .str z) (encodeEnv (extend i x))
def external {k:Nat}{arg:Fin k→Ty}(n:Nat)(x:Env arg):Word:=
  pairRaw (List.replicate n true) (encodeEnv x)
def externalize (w:Word):Word:=pairRaw (nth 0 w) (PCMRecordFields.tail w)
theorem externalize_rep:WRep externalize:=PCMPairFull.pair _ _ (nth_rep 0) tail_rep
theorem tail_extend {k:Nat}{arg:Fin k→Ty}(i:Nat)(x:Env arg):
    PCMRecordFields.tail (encodeEnv (extend i x))=encodeEnv x:=by
  unfold encodeEnv
  rw [List.ofFn_succ,ConePack.encode,tail_pairEncode]
  rfl
theorem externalize_exact {k:Nat}{arg:Fin k→Ty}(i:Nat)(x:Env arg):
    externalize (encodeEnv (extend i x))=external i x:=by
  have h:=projection (extend i x) (0:Fin (k+1))
  change nth 0 (encodeEnv (extend i x))=List.replicate i true at h
  rw [externalize,h,tail_extend]
  rfl

/-- Actual next encoded environment: advance the unary index once, and
retain the original parameter fields exactly, not a reconstructed value. -/
def nextCtx (w:Word):Word:=
  extendRaw (pairRaw (nth 0 w++[true]) (PCMRecordFields.tail w))
theorem nextCtx_rep:WRep nextCtx:=PCMWordCompFull.wordComp extendRaw _ extendRaw_rep
  (PCMPairFull.pair _ _ (ProducerClockFields.append_rep _ _ (nth_rep 0) (ProducerBasic.const_rep [true])) tail_rep)
theorem nextCtx_exact {k:Nat}{arg:Fin k→Ty}(i:Nat)(x:Env arg):
    nextCtx (encodeEnv (extend i x))=encodeEnv (extend (i+1) x):=by
  have h:=projection (extend i x) (0:Fin (k+1))
  change nth 0 (encodeEnv (extend i x))=List.replicate i true at h
  rw [nextCtx,h,tail_extend,show List.replicate i true++[true]=List.replicate (i+1) true by simp [List.replicate_succ']]
  exact extend_raw_exact x (i+1)

def recState {k:Nat}{arg:Fin k→Ty}(g:Op k arg .str)(h:Op (k+2) (StepCtx arg) .str)
    (t:Base (prepend arg))(x:Env arg)(i:Nat):Word:=stateWord i x (recurse g (callH h) t.op x i)

/-- Real initial and successor programs on the raw external/virtual state.
Both are actual ordinary native WRep, not abstract state maps. -/
theorem compilePieces {k:Nat}{arg:Fin k→Ty}(g:Op k arg .str)(h:Op (k+2) (StepCtx arg) .str)
    (t:Base (prepend arg))(hg:UniformOp g)(hh:UniformOp h):
    ∃ init body:Word→Word,WRep init ∧ WRep body ∧
      (∀ n x,init (external n x)=recState g h t x 0) ∧
      ∀ n x,body (recState g h t x n)=recState g h t x (n+1):=by
  obtain ⟨base,hbase,ebase⟩:=hg
  obtain ⟨step,hstep,estep⟩:=boundedStep_uniform h t hh
  let initial:=fun w=>pairRaw (base (right w)) (extendRaw (pairRaw [] (right w)))
  let body:=fun w=>pairRaw (step w) (nextCtx (right w))
  have hi:WRep initial:=PCMPairFull.pair _ _
    (PCMWordCompFull.wordComp base right hbase PCMRight.right_rep)
    (PCMWordCompFull.wordComp extendRaw _ extendRaw_rep
      (PCMPairFull.pair _ _ (ProducerBasic.const_rep []) PCMRight.right_rep))
  have hb:WRep body:=PCMPairFull.pair _ _ hstep
    (PCMWordCompFull.wordComp nextCtx right nextCtx_rep PCMRight.right_rep)
  refine ⟨initial,body,hi,hb,?_,?_⟩
  · intro n x
    unfold initial external recState stateWord
    rw [right_pair,ebase]
    have he:=extend_raw_exact x 0
    change extendRaw (pairRaw [] (encodeEnv x))=_ at he
    rw [he]
    rfl
  · intro n x
    unfold body recState stateWord
    rw [right_pair,nextCtx_exact,estep]
    rfl

theorem env_length {k:Nat}{arg:Fin k→Ty}(x:Env arg):
    (encodeEnv x).length=2*(∑ j,size (arg j) (x j))+2*k+1:=by
  unfold encodeEnv
  rw [ConePack.encode_exact]
  simp [List.map_ofFn,size_encoding,List.sum_ofFn]

theorem pairRaw_length (a b:Word):(pairRaw a b).length=2*a.length+b.length+1:=by
  simp [PCMPairFull.pair_raw,PCMPairTransforms.header]
  omega
theorem state_length {k:Nat}{arg:Fin k→Ty}(i:Nat)(x:Env arg)(z:Car .str):
    (stateWord i x z).length=2*z.val.length+2*i+(encodeEnv x).length+3:=by
  unfold stateWord
  rw [pairRaw_length,env_length,env_length,Fin.sum_univ_succ]
  change 2*z.val.length+ (2*(i+∑ j,size (arg j) (x j))+2*(k+1)+1)+1=_
  omega

theorem external_length {k:Nat}{arg:Fin k→Ty}(n:Nat)(x:Env arg):
    (external n x).length=2*n+(encodeEnv x).length+1:=by simp [external,pairRaw_length]

theorem budget_le_external {k:Nat}{arg:Fin k→Ty}(n i:Nat)(x:Env arg)(hi:i≤n):
    budget (extend i x)≤(external n x).length+2:=by
  rw [extend_budget,external_length,env_length]
  unfold budget
  omega

/-- Fixed ordinary bound for every genuine intermediate word (including
the current index and unchanged environment), not just the output. -/
theorem recState_bound {k:Nat}{arg:Fin k→Ty}(g:Op k arg .str)(h:Op (k+2) (StepCtx arg) .str)
    (t:Base (prepend arg))(x:Env arg)(n i:Nat)(hi:i≤n):
    (recState g h t x i).length+2≤((external n x).length+2)^(max g.exponent t.op.exponent+3):=by
  let b:=(external n x).length+2
  let e:=max g.exponent t.op.exponent
  have hb:2≤b:=by dsimp [b];omega
  have hz: (recurse g (callH h) t.op x i).val.length≤b^e:=
    (recurse_bound _ _ _ _ _).trans (Nat.pow_le_pow_left (budget_le_external n i x hi) e)
  have hbl:b≤b^(e+1):=by
    have h:b^1≤b^(e+1):=Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h
  have hp:b^(e+3)=b^e*b^3:=by rw [Nat.pow_add]
  have hz0:1≤b^e:=Nat.one_le_pow _ _ (by omega)
  have hmul:2*b^e+b+4≤b^(e+3):=by
    have hB:b≤b^e*b:=by exact Nat.le_mul_of_pos_left _ (by omega)
    have hsmall:2+b+4≤b^3:=by
      have h2:2*b≤b*b:=Nat.mul_le_mul_right _ hb
      rw [show (3:Nat)=2+1 by decide,Nat.pow_succ,pow_two]
      nlinarith
    rw [hp]
    have hc:=Nat.mul_le_mul_left (b^e) hsmall
    simp only [Nat.mul_add,Nat.add_mul] at hc
    nlinarith
  unfold recState
  rw [state_length]
  have he:(external n x).length=2*n+(encodeEnv x).length+1:=external_length n x
  change 2*(recurse g (callH h) t.op x i).val.length+2*i+(encodeEnv x).length+3+2≤b^(e+3)
  have hbExact:b=2*n+(encodeEnv x).length+3:=by dsimp [b];rw [he]
  omega

#print axioms externalize_exact
#print axioms nextCtx_exact
#print axioms compilePieces
#print axioms env_length
#print axioms recState_bound
end
end ATG.PaperII.SourceRecursionPlan
