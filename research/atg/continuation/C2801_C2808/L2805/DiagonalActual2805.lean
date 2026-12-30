import NormalizedFixed2797
import TotalPR2701
import UnderPR2685
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2709 ATG.PAResearch.L2693 ATG.PAResearch.L2589
open ATG.PAResearch.L2685 ATG.PAResearch.L2669 ATG.PAResearch.L2701
open ATG.PAResearch.L2653 ATG.PAResearch.L2717 ATG.PAResearch.L2773
open Arithmetic (feval teval push)
open Primrec
set_option maxHeartbeats 4000000

-- Raw genuine code: malformed formula input takes one fixed fallback.
def diagCode2805 (n:Nat):Nat:=
  gnumDF (instAny ((decodeDF n).getD contradictionFormula) (PATerm.numeral n))

theorem numeral_PR2805:Primrec PATerm.numeral:=by
  have h:Primrec (Nat.rec PATerm.zero (fun (_:Nat) t=>PATerm.succ t)) :=
    nat_rec₁ PATerm.zero ((ATG.PAResearch.L2685.succ_PR.comp snd).to₂)
  exact h.of_eq (by intro n; induction n <;> simp_all [PATerm.numeral])

theorem diagCode_PR2805:Nat.Primrec diagCode2805:=by
  apply Primrec.nat_iff.mp
  exact form_encode_PR.comp (instAny_PR.comp
    (option_getD.comp form_decode_PR (const contradictionFormula)) numeral_PR2805)

theorem diagCode_exact2805 (f:DFormula):
    diagCode2805 (gnumDF f)=gnumDF (instAny f (PATerm.numeral (gnumDF f))) := by
  rw [diagCode2805,decodeDF_gnumDF]
  rfl

noncomputable def diagGraph2805:StandardGraph diagCode2805:=
  Classical.choose (actual_PR_total_graph _ diagCode_PR2805)
theorem diagGraph_total2805:ModelTotal diagGraph2805:=
  Classical.choose_spec (actual_PR_total_graph _ diagCode_PR2805)

-- Row of actual represented primitive recursive graph is pinned by the
-- standard numeral input, even for arbitrary possibly nonstandard output.
theorem graph_numeral_unique2805 {f:Nat→Nat}(G:StandardGraph f)(hG:ModelTotal G)
    (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env)(n:Nat)(t:PATerm):
    feval A ρ (graphAt G (PATerm.numeral n) t)↔
        teval A ρ t=standardEmbed A (f n):=by
  obtain ⟨h,H⟩:=hG A P
  have hh:=sigma_standard_upward A P G.sigma (fun i=>if i=0 then n else f n)
    ((G.exact _).mpr rfl)
  have he:standardEmbed A (f n)=h (standardEmbed A n):=by
    have h' := (H _).mp hh
    exact h'
  rw [graphAt_model A H,numeralM_eval,numM_embed,←he]

-- Literal diagonal template with its first free variable the code of
-- the template; all other old coordinates are normalized by graphAt and normAt.
noncomputable def diagTemplate2805:DFormula:=
  .ex (dand (graphAt diagGraph2805 (.var 1) (.var 0))
    (.neg (normAt2797 (.var 0))))

noncomputable def godel2805:DFormula:=
  instAny diagTemplate2805 (PATerm.numeral (gnumDF diagTemplate2805))

-- Evaluate the template on an arbitrary standard code without reducing
-- its enormous numeral or expanding the chosen graph syntax.
theorem template_value2805 (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env)(n:Nat):
    feval A (push (standardEmbed A n) ρ) diagTemplate2805 ↔
      ¬OrderProvRel A P (standardEmbed A (diagCode2805 n)):=by
  change (∃y:A.α,feval A (push y (push (standardEmbed A n) ρ))
    (dand (graphAt diagGraph2805 (.var 1) (.var 0)) (.neg (normAt2797 (.var 0)))))↔_
  obtain ⟨h,H⟩:=diagGraph_total2805 A P
  have hh:=sigma_standard_upward A P diagGraph2805.sigma (fun i=>if i=0 then n else diagCode2805 n)
    ((diagGraph2805.exact _).mpr rfl)
  have he:standardEmbed A (diagCode2805 n)=h (standardEmbed A n):=(H _).mp hh
  have hgraph (y:A.α):
      feval A (push y (push (standardEmbed A n) ρ)) (graphAt diagGraph2805 (.var 1) (.var 0))↔
      y=standardEmbed A (diagCode2805 n):=by
    have hm := graphAt_model A H (.var 1) (.var 0) (push y (push (standardEmbed A n) ρ))
    change _ ↔ y=h (standardEmbed A n) at hm
    exact hm.trans (Iff.of_eq (congrArg (fun z=>y=z) he.symm))
  have hneg (y:A.α):
      feval A (push y (push (standardEmbed A n) ρ)) (.neg (normAt2797 (.var 0)))↔
        ¬OrderProvRel A P y:=
    not_congr (normAt_model A P (push y (push (standardEmbed A n) ρ)) (.var 0))
  simp only [Arithmetic.dand_eval,hgraph,hneg]
  constructor
  · rintro ⟨y,rfl,hn⟩;exact hn
  · intro h;exact ⟨_,rfl,h⟩

-- Actual Gödel sentence, not an assumed fixed-point proposition.
theorem godel_fixed2805 (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ godel2805↔¬feval A ρ (normOf2797 godel2805):=by
  let n:=gnumDF diagTemplate2805
  have hc: diagCode2805 n=gnumDF godel2805:=diagCode_exact2805 _
  have h1:feval A ρ godel2805↔feval A (push (standardEmbed A n) ρ) diagTemplate2805:=by
    change feval A ρ (instAny diagTemplate2805 (PATerm.numeral n))↔_
    rw [instAny_eval,numeralM_eval,numM_embed]
  have h2:feval A ρ (normOf2797 godel2805)↔OrderProvRel A P (standardEmbed A (gnumDF godel2805)):=by
    change feval A ρ (normAt2797 (PATerm.numeral (gnumDF godel2805)))↔_
    rw [normAt_model A P,numeralM_eval,numM_embed]
  exact h1.trans ((template_value2805 A P ρ n).trans
    ((Iff.of_eq (congrArg (fun c=>¬OrderProvRel A P (standardEmbed A c)) hc)).trans (not_congr h2.symm)))

#print axioms numeral_PR2805
#print axioms diagCode_PR2805
#print axioms diagCode_exact2805
#print axioms diagGraph_total2805
#print axioms graph_numeral_unique2805
#print axioms template_value2805
#print axioms godel_fixed2805
end ATG.PAResearch.L2781
