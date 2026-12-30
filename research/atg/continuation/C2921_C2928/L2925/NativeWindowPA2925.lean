import PowerOrder2925
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval push)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem nativeTerminalMono2925(v:Bool)(e z d D:A.α)(hd:leP A d D)
    (h:NumericTerminal A P v e z d):NumericTerminal A P v e z D:=by
  rw [numeric_terminal_exact A P,actual_terminal_iff_power A P] at h ⊢
  obtain ⟨t,q,b,n,Z,hrec,y,hy,ht⟩:=h
  let B:=A.add n (twoA A)
  have hbase:leP A (oneA A) B:=
    le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (add_ge_right A C _ _)
  obtain ⟨Y,hY,_⟩:=pow_graph_total_unique A P B D
  exact ⟨t,q,b,n,Z,hrec,Y,hY,le_trans A C _ _ _ ht (powerGraphMono2925 A P B d D y Y hbase hd hy hY)⟩

include P in
theorem nativeGoodMono2925(e z d D:A.α)(hd:leP A d D)
    (h:¬NumericBad A P e d z):¬NumericBad A P e D z:=by
  rintro ⟨hm,hbad⟩
  have hg:(NumericTerminal A P true e z d∧NumericSat A P z)∨
      (NumericTerminal A P false e z d∧¬NumericSat A P z):=
    Classical.byContradiction (fun hn=>h ⟨hm,hn⟩)
  apply hbad
  rcases hg with ⟨ht,hs⟩|⟨ht,hs⟩
  · exact Or.inl ⟨nativeTerminalMono2925 A P true e z d D hd ht,hs⟩
  · exact Or.inr ⟨nativeTerminalMono2925 A P false e z d D hd ht,hs⟩

-- Literal formula whose outer witness is an actual positive degree,
-- using the already checked bounded native GOOD verdict certificate.
-- Env [degree,z,dummy,e], inner env [w,degree,z,dummy,e].
def degreeGoodMap2925:TS
  | 0 => .var 0
  | 1 => .var 2
  | 2 => .var 1
  | 3 => .var 4
  | _ => .zero
def degreeGoodD2925:DFormula:=
  dand (dle (.succ .zero) (.var 0)) (.ex (substF degreeGoodMap2925 (verdictMatrix2845 false)))

include P in
theorem degreeGoodModel2925(e z d dummy:A.α):
    feval A (matrixEnv2829 A e dummy z d) degreeGoodD2925↔
      leP A (oneA A) d∧¬NumericBad A P e d z:=by
  unfold degreeGoodD2925
  rw [Arithmetic.dand_eval,dle_eval_pure]
  have he(w:A.α):Arithmetic.envT A (push w (matrixEnv2829 A e dummy z d)) degreeGoodMap2925=
      matrixEnv2829 A e d z w:=by
    funext i;rcases i with _|_|_|_|i <;> rfl
  change (leP A (oneA A) d ∧∃w,feval A (push w (matrixEnv2829 A e dummy z d))
      (substF degreeGoodMap2925 (verdictMatrix2845 false)))↔_
  simp only [Arithmetic.substF_eval,he]
  exact and_congr Iff.rfl (goodCertExact2845 A P _ _ _).symm

-- Genuine model-level finite maximum of positive degrees at one e.
-- This supplies all the old native terminal records at a common clock.
-- The only remaining premise is actual unclocked per-input totality
-- of the chosen exhaustive native code in each genuine PA model.
include P in
theorem nativeFiniteDegree2925(e:A.α)
    (h:∀z,∃d,leP A (oneA A) d∧¬NumericBad A P e d z):
    ∀N,∃D,leP A (oneA A) D∧∀z,ltP A z N→¬NumericBad A P e D z:=by
  have htot:∀z,∃d,feval A (matrixEnv2829 A e A.zero z d) degreeGoodD2925:=by
    intro z
    obtain ⟨d,hd⟩:=h z
    exact ⟨d,(degreeGoodModel2925 A P _ _ _ _).mpr hd⟩
  intro N
  obtain ⟨B,hB⟩:=collectionTotal2845 A P degreeGoodD2925 e A.zero htot N
  let D:=A.succ B
  refine ⟨D,(succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr (zero_le A C B)),?_⟩
  intro z hz
  obtain ⟨d,hd,hgood⟩:=hB z hz
  have hgood':= (degreeGoodModel2925 A P _ _ _ _).mp hgood
  have hle:leP A d D:=le_trans A C _ _ _ (lt_le A _ _ hd) (lt_le A _ _ (lt_self_succ A C B))
  exact nativeGoodMono2925 A P e z d D hle hgood'.2

#print axioms nativeTerminalMono2925
#print axioms nativeGoodMono2925
#print axioms degreeGoodModel2925
#print axioms nativeFiniteDegree2925
end ATG.PAResearch.L2781
