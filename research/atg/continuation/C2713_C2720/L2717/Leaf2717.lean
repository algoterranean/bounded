import PlusProofFormula2709
import Dispatcher2693
namespace ATG.PAResearch.L2717
open PNP.Meta.PA Primrec ATG.PAResearch.L2677 ATG.PAResearch.L2685
open ATG.PAResearch.L2693 ATG.PAResearch.L2701
open ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2621
open Arithmetic (feval teval push)
set_option maxHeartbeats 2000000

-- Only local leaf rules: previous-line references see an empty list,
-- and therefore cannot succeed. This preserves all actual tags 0..18.
def leafOK (p c:Nat):Bool:=
  decide ((checkLinePlus [] (Denumerable.ofNat Line p)).map gnumDF=some c)
theorem leafOK_PR:Primrec₂ leafOK:=by
  apply Primrec₂.mk
  exact (Primrec.eq.comp
    ((option_map₁ form_encode_PR).comp (checkLinePlus_PR.comp (const []) ((Primrec.ofNat Line).comp fst)))
    (option_some.comp snd)).decide
def leafNum (n:Nat):Nat:=if leafOK n.unpair.1 n.unpair.2 then 1 else 0
theorem leafNum_PR:Nat.Primrec leafNum:=by
  apply (Primrec₂.unpaired'.mpr ((Primrec.cond (Primrec₂.uncurry.mpr leafOK_PR)
    (const 1) (const 0)).to₂)).of_eq
  intro n;unfold leafNum Nat.unpaired;simp only [Function.uncurry]
  cases leafOK n.unpair.1 n.unpair.2 <;> rfl

noncomputable def leafGraph:StandardGraph leafNum:=Classical.choose (actual_PR_total_graph leafNum leafNum_PR)
theorem leafGraph_total:ModelTotal leafGraph:=Classical.choose_spec (actual_PR_total_graph leafNum leafNum_PR)

-- The free variable 0 is literal formula Gödel code. Bind raw line p and
-- pair n, then demand the actual leaf checker output =1 on that pair.
noncomputable def LeafD:DFormula:=
  .ex (.ex (dand (pairAt (.var 1) (.var 2) (.var 0)) (graphAt leafGraph (.var 0) (.succ .zero))))
noncomputable def LeafSigma:Sigma LeafD:=
  sigma_ex (sigma_ex (sigma_and (pairAt_sigma _ _ _) (graphAt_sigma leafGraph _ _)))

theorem LeafD_standard (ρ:Nat→Nat):
    feval StandardNat ρ LeafD↔∃l:Line,∃f:DFormula,checkLinePlus [] l=some f∧gnumDF f=ρ 0:=by
  change (∃p n:Nat,feval StandardNat (push n (push p ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,pairAt_exact,graphAt_exact]
  change (∃p n:Nat,n=Nat.pair p (ρ 0)∧1=leafNum n)↔_
  constructor
  · rintro ⟨p,n,rfl,h⟩
    have he:leafOK p (ρ 0)=true:=by simpa [leafNum] using h
    unfold leafOK at he
    have hh:(checkLinePlus [] (Denumerable.ofNat Line p)).map gnumDF=some (ρ 0):=of_decide_eq_true he
    cases hc:checkLinePlus [] (Denumerable.ofNat Line p) with
    | none=>rw [hc] at hh;contradiction
    | some f=>rw [hc] at hh;exact ⟨_,f,hc,Option.some.inj hh⟩
  · rintro ⟨l,f,hl,hf⟩
    let p:=Encodable.encode l
    refine ⟨p,Nat.pair p (ρ 0),rfl,?_⟩
    have he:leafOK p (ρ 0)=true:=by
      unfold leafOK
      apply decide_eq_true
      change (checkLinePlus [] (Denumerable.ofNat Line (Encodable.encode l))).map gnumDF=some (ρ 0)
      rw [Denumerable.ofNat_encode,hl]
      exact congrArg some hf
    simpa [leafNum,he]

-- Substitution into a literal unary predicate. Arbitrary ambient tail
-- is normalized; this permits reuse at any trace index.
def oneMap (x:PATerm):TS
  | 0=>x
  | _=>.zero
noncomputable def leafAt (x:PATerm):DFormula:=substF (oneMap x) LeafD
noncomputable def leafAt_sigma (x:PATerm):Sigma (leafAt x):=sigma_subst _ LeafSigma

def LeafRel (A:Arithmetic) (x:A.α):Prop:=feval A (push x (fun _=>A.zero)) LeafD

theorem leafAt_model (A:Arithmetic) (ρ:A.Env) (x:PATerm):
    feval A ρ (leafAt x)↔LeafRel A (teval A ρ x):=by
  rw [leafAt,Arithmetic.substF_eval]
  have he:Arithmetic.envT A ρ (oneMap x)=push (teval A ρ x) (fun _=>A.zero):=by
    funext i;cases i <;> rfl
  rw [he]
  rfl

theorem leafRel_standard (c:Nat):
    LeafRel StandardNat c↔∃l:Line,∃f:DFormula,checkLinePlus [] l=some f∧gnumDF f=c:=
  LeafD_standard _

#print axioms leafOK_PR
#print axioms leafNum_PR
#print axioms LeafSigma
#print axioms LeafD_standard
#print axioms leafAt_model
end ATG.PAResearch.L2717
