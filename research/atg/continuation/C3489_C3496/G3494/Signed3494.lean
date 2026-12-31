import ActualCap3478
import ExactInvariance3486
namespace G3494
open G3446 G3462 G3470 G3478 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.PrefixVerifier
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.PaperII.BinarySharpSAT1071
set_option maxHeartbeats 3000000

def ClockedReply (M:Model)(E F w:M.Str)(d:M.Num):Prop:=
  (ClockedTerminalI M true E F d∧OrdinarySatI M F)∨
  (ClockedTerminalI M false E F d∧¬actualVal M F w)

def SignedI (M:Model):Prop:=
  ∃E:M.Str,∃d:M.Num,M.le M.one d∧ValidDecCodeI M E∧
    ∀F:M.Str,MarkedI M F→∀w:M.Str,M.le (M.length w) (suc M (M.length F))→ClockedReply M E F w d

-- D itself supplies both polarities. No sign-uniqueness required forward.
theorem D_signed (M:Model)(h:OrdinaryTDecI M):SignedI M:=by
  obtain ⟨E,d,hd,hE,h⟩:=h
  refine ⟨E,d,hd,hE,?_⟩
  intro F hF w _
  rcases h F hF with ⟨ht,hs⟩|⟨ht,hs⟩
  · exact Or.inl ⟨ht,hs⟩
  · exact Or.inr ⟨ht,fun hw=>hs ⟨w,hw⟩⟩

-- This is the actual ordinary clocked verifier, not a hypothetical
-- challenge oracle. Any real Val witness fits the bounded challenge.
theorem signed_D {P:Structure}{M:Model}(B:Bridge P M)(S:SharpContext B)
    (O:TraceOrder M)(HV:Satisfies M V0.Axiom)(h:SignedI M):OrdinaryTDecI M:=by
  obtain ⟨E,d,hd,hE,h⟩:=h
  refine ⟨E,d,hd,hE,?_⟩
  intro F hF
  have hs:=local_signU (α:=M.Str) (actualVal M F)
    (fun w=>M.le (M.length w) (suc M (M.length F)))
    (ClockedTerminalI M true E F d) (ClockedTerminalI M false E F d)
    (fun w hw=>val_width M HV F w _ hw)
    (h F hF) ⟨F,le_suc (basic_facts M HV (fun _=>F)) _ _ (le_refl (basic_facts M HV (fun _=>F)) _)⟩
    (fun hy hn=>(by decide : true≠false) (actual_ClockedTerminalI_sign B S O E F d d true false hy hn))
  change (ClockedTerminalI M true E F d ∧ (∃a,actualVal M F a))∨
    (ClockedTerminalI M false E F d∧¬∃a,actualVal M F a)
  classical
  by_cases hex:∃a,actualVal M F a
  · exact Or.inl ⟨hs.1.mpr hex,hex⟩
  · exact Or.inr ⟨hs.2.mpr hex,hex⟩

-- A literal free-string renaming respecting every full binder.
def lift (f:Nat→Nat):Nat→Nat:=fun i=>match i with | 0=>0 | j+1=>f j+1

def shiftS (f:Nat→Nat):FullFormula→FullFormula
  | .bounded p=>.bounded (subBound NTerm.var f p)
  | .truth=>.truth
  | .falsum=>.falsum
  | .not p=>.not (shiftS f p)
  | .and p q=>.and (shiftS f p) (shiftS f q)
  | .or p q=>.or (shiftS f p) (shiftS f q)
  | .implies p q=>.implies (shiftS f p) (shiftS f q)
  | .allN p=>.allN (shiftS f p)
  | .someN p=>.someN (shiftS f p)
  | .allS p=>.allS (shiftS (lift f) p)
  | .someS p=>.someS (shiftS (lift f) p)

theorem shift_eval (M:Model)(p:FullFormula):
    ∀(f:Nat→Nat)(n:NEnv M)(s:SEnv M),FullFormula.Holds M n s (shiftS f p)↔FullFormula.Holds M n (s∘f) p:=by
  induction p with
  | bounded p =>
    intro f n s
    simp only [shiftS,FullFormula.Holds,eval_subBound]
    rfl
  | truth=>intros;rfl
  | falsum=>intros;rfl
  | not p hp=>intros;simp only [shiftS,FullFormula.Holds,hp]
  | and p q hp hq | or p q hp hq | implies p q hp hq=>intros;simp only [shiftS,FullFormula.Holds,hp,hq]
  | allN p hp | someN p hp=>intros;simp only [shiftS,FullFormula.Holds,hp]
  | allS p hp | someS p hp=>
    intro f n s
    have he (a:M.Str):push a s∘lift f=push a (s∘f):=by funext j;cases j <;> rfl
    simp only [shiftS,FullFormula.Holds,hp,he]

def valChallenge:Formula:=subBound (fun _=>.zero) (fun i=>if i=0 then 1 else 0) ordinaryRawVerifierFormula

theorem valChallenge_exact (M:Model)(n:NEnv M)(s:SEnv M):
    Eval M n s valChallenge↔actualVal M (s 1) (s 0):=by
  unfold valChallenge actualVal
  rw [eval_subBound]
  have h:subSEnv M s (fun i=>if i=0 then 1 else 0)=rawInputs M (s 1) (s 0):=by
    funext i;by_cases hi:i=0 <;> simp [subSEnv,rawInputs,hi]
  rw [h];rfl

def SignedFormula:FullFormula:=
  .someS (.someN (.and (.bounded (.le .one (.var 0))) (.and validDecCodeFull
    (.allS (.implies (.bounded markedFormula)
      (.allS (.implies (.bounded (.le (.length 0) (.add (.length 1) .one)))
        (.or (.and (shiftS Nat.succ (clockedTerminalFull true)) (shiftS Nat.succ ordinaryRawSatFull))
          (.and (shiftS Nat.succ (clockedTerminalFull false)) (.not (.bounded valChallenge)))))))))))

theorem signed_formula_exact (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(s:SEnv M):
    FullFormula.Holds M n s SignedFormula↔SignedI M:=by
  simp only [SignedFormula,SignedI,ClockedReply,FullFormula.Holds,validDecCodeFull_semI,
    markedFormula_semI M HV,shift_eval,clockedTerminalFull_semI,ordinaryRawSatFull_sem,valChallenge_exact,
    Eval,evalTerm,push,Function.comp_apply,suc]

def BinarySigned:Form 0:=closed SignedFormula

theorem binary_signed_equiv {P:Structure}{M:Model}(B:Bridge P M)(S:SharpContext B)
    (O:TraceOrder M)(HV:Satisfies M V0.Axiom):
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinarySigned↔ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec:=by
  unfold BinarySigned BinaryTDec
  -- direct closed compiler semantics for any actual bridge
  unfold closed
  rw [compile_exact B,compile_exact B,signed_formula_exact _ HV,OrdinaryTDecFormula_sem _ HV]
  exact ⟨signed_D B S O HV,D_signed M⟩

#print axioms D_signed
#print axioms signed_D
#print axioms shift_eval
#print axioms valChallenge_exact
#print axioms signed_formula_exact
#print axioms binary_signed_equiv
end G3494
