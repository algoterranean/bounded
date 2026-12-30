import OneBinderProof2741
namespace ATG.PAResearch.L2749
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Actual finite collection in arbitrary PA: all proof receipts of the
-- first k formula instances fit into a single accepted internal trace.
-- q represents the formula code on environment [numeral code, parameters].
-- It is a fixed actual arithmetic term, not an arbitrary external function.
def proofQMap:TS
  | 0=>.var 0
  | i+1=>.var (i+3)
def coverQMap:TS
  | 0=>.var 1
  | i+1=>.var (i+7)

-- Env [k,params], bind i<k then numeral code u.
noncomputable def rowProofsD (q:PATerm):DFormula:=dallBelow (.var 0)
  (.ex (dand (numeralAt (.var 1) (.var 0)) (quantProvAt (substT proofQMap q))))
noncomputable def rowProofsSigma (q:PATerm):Sigma (rowProofsD q):=
  sigma_dall _ (sigma_ex (sigma_and (numeralAtSigma _ _) (quantProvAtSigma _)))

-- Env [k,params], bind n,a,b; all i<k have a line j<=n
-- containing q(numeral-code(i),params) in the SAME trace.
noncomputable def coverRowsD (q:PATerm):DFormula:=dallBelow (.var 3)
  (.ex (dand (numeralAt (.var 1) (.var 0))
    (.ex (dand (dle (.var 0) (.var 5))
      (dbeta (.var 4) (.var 3) (.var 0) (substT coverQMap q))))))

noncomputable def collectD (q:PATerm):DFormula:=.ex (.ex (.ex
  (dand (quantProofTraceAt (.var 2) (.var 1) (.var 0)) (coverRowsD q))))
def coverRowsSigma (q:PATerm):Sigma (coverRowsD q):=
  sigma_dall _ (sigma_ex (sigma_and (numeralAtSigma _ _)
    (sigma_ex (sigma_and (sigma_of_bounded (.le _ _)) (sigma_beta _ _ _ _)))))
noncomputable def collectSigma (q:PATerm):Sigma (collectD q):=
  sigma_ex (sigma_ex (sigma_ex (sigma_and (quantProofTraceAtSigma _ _ _) (coverRowsSigma q))))

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def RowProofs (q:PATerm)(ρ:A.Env)(k:A.α):Prop:=
  ∀i,ltP A i k→∃u,NumRel A P i u∧QuantProvRel A P (teval A (push u ρ) q)
def CoverRows (q:PATerm)(ρ:A.Env)(k n a b:A.α):Prop:=
  ∀i,ltP A i k→∃u j,NumRel A P i u∧leP A j n∧
    betaM A P a b j=teval A (push u ρ) q
def Collect (q:PATerm)(ρ:A.Env)(k:A.α):Prop:=
  ∃n a b,QuantProofTraceRel A P n a b∧CoverRows A P q ρ k n a b

theorem rowQ_eval (ρ:A.Env)(i k u:A.α)(q:PATerm):
    teval A (push u (push i (push k ρ))) (substT proofQMap q)=teval A (push u ρ) q:=by
  rw [Arithmetic.substT_eval]
  congr 1
  funext j;cases j <;> rfl

theorem rowProofs_model (ρ:A.Env)(k:A.α)(q:PATerm):feval A (push k ρ) (rowProofsD q)↔RowProofs A P q ρ k:=by
  rw [rowProofsD,pure_dall A P]
  change (∀i,ltP A i k→∃u,feval A (push u (push i (push k ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,numeralAt_model A P,quantProvAt_model A P,rowQ_eval]
  rfl

theorem coverQ_eval (ρ:A.Env)(i k u j n a b:A.α)(q:PATerm):
    teval A (push j (push u (push i (push b (push a (push n (push k ρ))))))) (substT coverQMap q)=
      teval A (push u ρ) q:=by
  rw [Arithmetic.substT_eval]
  congr 1
  funext z;cases z <;> rfl

theorem coverRows_model (ρ:A.Env)(k n a b:A.α)(q:PATerm):
    feval A (push b (push a (push n (push k ρ)))) (coverRowsD q)↔CoverRows A P q ρ k n a b:=by
  rw [coverRowsD,pure_dall A P]
  change (∀i,ltP A i k→∃u,feval A (push u (push i (push b (push a (push n (push k ρ)))))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,numeralAt_model A P]
  change (∀i,ltP A i k→∃u,NumRel A P i u∧∃j,feval A (push j (push u (push i (push b (push a (push n (push k ρ))))))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dle_eval_pure,betaAt_model A P,coverQ_eval]
  change (∀i,ltP A i k→∃u,NumRel A P i u∧∃j,leP A j n∧teval A (push u ρ) q=betaM A P a b j)↔_
  constructor
  · intro h i hi;obtain ⟨u,hu,j,hj,he⟩:=h i hi;exact ⟨u,j,hu,hj,he.symm⟩
  · intro h i hi;obtain ⟨u,j,hu,hj,he⟩:=h i hi;exact ⟨u,hu,j,hj,he.symm⟩

theorem collect_model (ρ:A.Env)(k:A.α)(q:PATerm):feval A (push k ρ) (collectD q)↔Collect A P q ρ k:=by
  change (∃n a b,feval A (push b (push a (push n (push k ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,quantProofTraceAt_model A P,coverRows_model A P]
  rfl

-- Build one accepted internal trace with an indexed line for each input
-- below k, using literal PA induction on an IMPLICATION of literal
-- row-proof and collection formulas. Neither k nor proof lengths
-- are assumed standard, and no external choice of an infinite list is used.
theorem finite_collect (ρ:A.Env)(k:A.α)(q:PATerm)(h:RowProofs A P q ρ k):
    Collect A P q ρ k:=by
  let p:DFormula:=.imp (rowProofsD q) (collectD q)
  have hx (z:A.α):feval A (push z ρ) p↔(RowProofs A P q ρ z→Collect A P q ρ z):=by
    change (feval A (push z ρ) (rowProofsD q)→feval A (push z ρ) (collectD q))↔_
    rw [rowProofs_model A P,collect_model A P]
  have hb:feval A (push A.zero ρ) p:=by
    apply (hx _).mpr
    intro _
    have he:QuantProvRel A P (eqCodeM A (zeroCodeM A) (zeroCodeM A)):=
      propProv_embeds A P (eqProv_embeds A P (eq_refl A P (guard_zero A P)))
    obtain ⟨n,a,b,hn,_⟩:=he
    exact ⟨n,a,b,hn,fun i hi=>False.elim (not_lt_zero A C i hi)⟩
  have hs (z:A.α)(hz:feval A (push z ρ) p):feval A (push (A.succ z) ρ) p:=by
    apply (hx _).mpr
    intro hrows
    have hpre:RowProofs A P q ρ z:=fun i hi=>hrows i (lt_trans A C _ _ _ hi (lt_self_succ A C z))
    obtain ⟨n,a,b,ht,hcover⟩:=(hx _).mp hz hpre
    obtain ⟨u,hu,m,d,e,hm,he⟩:=hrows z (lt_self_succ A C z)
    obtain ⟨r,s,hcopy⟩:=copy_rel_exists A P n a b d e (A.succ m)
    let last:=A.add n (A.succ m)
    have htrace:QuantProofTraceRel A P last r s:=quant_proof_copy_trace A P n a b m d e r s ht hm hcopy
    refine ⟨last,r,s,htrace,?_⟩
    intro i hi
    rcases (lt_succ_cases A C _ _).mp hi with hil|rfl
    · obtain ⟨v,j,hv,hj,he'⟩:=hcover i hil
      exact ⟨v,j,hv,le_trans A C _ _ _ hj (add_ge_left A _ _),(hcopy.1 j hj).trans he'⟩
    · have hh:shift A n m=last:=by unfold shift last;rw [succ_add A C,(C).addS]
      refine ⟨u,last,hu,le_refl A C _,?_⟩
      rw [←hh]
      exact (hcopy.2 m (lt_self_succ A C _)).trans he
  exact (hx _).mp (P.2 p ρ hb hs k) h

#print axioms rowQ_eval
#print axioms rowProofsSigma
#print axioms collectSigma
#print axioms rowProofs_model
#print axioms coverRows_model
#print axioms collect_model
#print axioms finite_collect
end ATG.PAResearch.L2749
