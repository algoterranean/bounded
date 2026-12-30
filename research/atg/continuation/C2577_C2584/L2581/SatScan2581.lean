import NumericLength2581
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open Arithmetic (feval push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P
local notation "G" => actualWordGraphs E H (expanded_beta A C0) (expanded_induction A C0) Q (expanded_length_laws A C0)

-- Output, candidate assignment, marked input. The actual compiled raw
-- verifier used to check that candidate, not an abstract SAT oracle.
def rawScanMap : TS
  | 0=>.var 0
  | 1=>.var 2
  | _=>.var 1

def rawScanChild : DFormula := substF rawScanMap rawCheckD

theorem raw_graph_bool (z w v:A.α):
    feval E (push v (rawEnv A z w)) rawCheckD ↔ BoolRel A v (Check A P rawCheckD (rawEnv A z w)) := by
  unfold Check rawCheckD
  rw [checker_graph_eval A P,checker_graph_eval A P]
  exact boolRel_congr A _ (by
    constructor
    · intro h;exact Or.inl ⟨h,rfl⟩
    · rintro (⟨h,_⟩|⟨_,h⟩)
      · exact h
      · exact False.elim ((C0).noZero A.zero h))

theorem rawScanChild_eval (z w v:A.α):
    feval E (push v (push w (fun _=>z))) rawScanChild ↔ BoolRel A v (Check A P rawCheckD (rawEnv A z w)) := by
  unfold rawScanChild
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E (push v (push w (fun _=>z))) rawScanMap=push v (rawEnv A z w):=by
    funext i;rcases i with _|_|i <;> rfl
  rw [he]
  exact raw_graph_bool A P _ _ _

-- Free output0,input1. Bind length L and numerical bound y=2^(L+2).
-- After L,y: y0,L1,out2,z3. Scan child at every w<y.
def satScanMap : TS
  | 0=>.var 2
  | 1=>.var 0
  | _=>.var 3

def satScanD : DFormula :=
  .ex (.ex (dand (dand (lenD (.var 3) (.var 1))
    (powAt twoT (.succ (.succ (.var 1))) (.var 0)))
    (substF satScanMap (scanGraphD rawScanChild))))

theorem satScanD_eval (z v:A.α):
    feval E (push v (fun _=>z)) satScanD↔BoolRel A v (NumericSat A P z) := by
  unfold satScanD
  change (∃l y,feval E (push y (push l (push v (fun _=>z)))) (dand _ _))↔_
  have he (l y:A.α):Arithmetic.envT E (push y (push l (push v (fun _=>z)))) satScanMap=push v (push y (fun _=>z)) := by
    funext i;rcases i with _|_|i <;> rfl
  have hp (l y:A.α):feval E (push y (push l (push v (fun _=>z))))
      (powAt twoT (.succ (.succ (.var 1))) (.var 0))↔
      PowGraph A P (twoA A) (A.succ (A.succ l)) y:=by
    rw [feval_expanded A C0,powAt_eval A P];rfl
  simp only [Arithmetic.dand_eval,lenD_graph E H Q G,hp,Arithmetic.substF_eval,he]
  have hs (y:A.α):feval E (push v (push y (fun _=>z))) (scanGraphD rawScanChild)↔
      BoolRel A v (∃w,ltP A w y∧Check A P rawCheckD (rawEnv A z w)):=
    scan_bool_eval A P _ _ _ _ _ (rawScanChild_eval A P z)
  constructor
  · rintro ⟨l,y,⟨hl,hpow⟩,hb⟩
    have hl':l=(M).length z:=hl
    subst l
    have hp:PowGraph A P (twoA A) (A.succ (A.succ ((M).length z))) y:=hpow
    have hbool:BoolRel A v (∃w,ltP A w y∧Check A P rawCheckD (rawEnv A z w)):=(hs y).mp hb
    apply (boolRel_congr A _ _).mp hbool
    rw [numeric_sat_finite A P]
    constructor
    · intro h;exact ⟨y,hp,h⟩
    · rintro ⟨u,hu,h⟩
      obtain ⟨w,hw,huniq⟩:=pow_graph_total_unique A P (twoA A) (A.succ (A.succ ((M).length z)))
      have hye:= (huniq _ hp).trans (huniq _ hu).symm
      rwa [←hye] at h
  · intro hb
    obtain ⟨y,hp,hu⟩:=pow_graph_total_unique A P (twoA A) (A.succ (A.succ ((M).length z)))
    refine ⟨(M).length z,y,⟨rfl,hp⟩,?_⟩
    apply (hs y).mpr
    apply (boolRel_congr A _ _).mp hb
    rw [numeric_sat_finite A P]
    constructor
    · rintro ⟨u,hu',h⟩
      rwa [hu u hu'] at h
    · intro h;exact ⟨y,hp,h⟩

theorem satScan_total_unique (z:A.α):
    ∃v,feval E (push v (fun _=>z)) satScanD ∧
      ∀w,feval E (push w (fun _=>z)) satScanD→w=v := by
  obtain ⟨v,hv⟩:=boolRel_total A (NumericSat A P z)
  exact ⟨v,(satScanD_eval A P _ _).mpr hv,fun w hw=>boolRel_unique A _ _ _ ((satScanD_eval A P _ _).mp hw) hv⟩

#print axioms satScanD_eval
#print axioms satScan_total_unique
end ATG.PAResearch.L2581
