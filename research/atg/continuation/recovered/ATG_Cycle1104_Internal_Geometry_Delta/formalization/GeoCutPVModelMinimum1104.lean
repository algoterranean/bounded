import GeoCutPVModelResidual1104

/-! The previous attained-minimum premise follows from actual one-block
bounded universal ordinary induction. No externally supplied minimum or
true-universal arithmetic correctness law remains. -/
namespace ATG.GeoCutPVModelMinimum1104
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.GeoLOCBoundedMin1098 ATG.GeoCutPVMinTheory1099 ATG.GeoCutPVResidual1100 ATG.GeoCutPVSentence1099
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelResidual1104
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000

theorem minimum_from_oneBlockM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}
    (B U:Term n)(C:Code (n+1))(x:Env M n):Holds M x (minimumInstance B U C):=by
  intro hbase
  obtain ⟨c,hc,s,hs,he⟩:=(attainedBounded_sem M x B U C).mp hbase
  by_contra hnone
  let t:Term (n+2):=.app C (Fin.cases (.var 0) (fun j=>.var j.succ.succ))
  let p:OpenFormula (n+2):=.imp (.le t (weaken (weaken U))) (.le (.var 1) t)
  let F:BForm (n+1):=.allLE (weaken B) (.openF p)
  have hsem:∀ k,Holds M (extend k x) (bEmbed F)↔
    ∀ y,M.le y (value M B x)→M.le (M.func C (extend y x)) (value M U x)→M.le k (M.func C (extend y x)):=by
    intro k;unfold F;rw [all_sem,value_weaken]
    have hs':∀ y,value M t (extend y (extend k x))=M.func C (extend y x):=
      fun y=>attain_cost_value M C x y k
    constructor
    · intro hh y hy hu
      have ht:=hh y hy
      change M.le (value M t (extend y (extend k x))) (value M (weaken (weaken U)) (extend y (extend k x)))→
        M.le k (value M t (extend y (extend k x))) at ht
      rw [hs',value_weaken,value_weaken] at ht;exact ht hu
    · intro hh y hy
      change M.le (value M t (extend y (extend k x))) (value M (weaken (weaken U)) (extend y (extend k x)))→
        M.le k (value M t (extend y (extend k x)))
      rw [hs',value_weaken,value_weaken];exact hh y hy
  have hP:∀ k,∀ y,M.le y (value M B x)→M.le (M.func C (extend y x)) (value M U x)→M.le k (M.func C (extend y x)):=by
    apply single_induction M F x (hb.2 (weaken B) p x) _ hsem
    · intro y hy hu;exact zero_leM M h _
    · intro k ih y hy hu
      have hk:=ih y hy hu
      apply (succ_leM M h _ _).mpr
      refine ⟨hk,?_⟩
      intro hke
      apply hnone
      apply (minimumAttained_sem M x B U C).mpr
      refine ⟨k,?_,⟨y,hy,hke.symm⟩,?_⟩
      · rw [hke];exact hu
      · intro v hv hvatt
        obtain ⟨w,hw,hwv⟩:=hvatt
        rw [←hwv] at hv ⊢;exact ih w hw hv
  have hbad:=hP (succM M c) s hs (by rw [he];exact hc)
  rw [he] at hbad;exact not_succ_le_self M h c hbad

theorem closedMin_internalM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):
    Holds M Fin.elim0 closedMin:=by
  intro q n a
  exact minimum_from_oneBlockM M h hi hb _ _ _ _

/-- The exact original natural rank-one cut local-optimum sentence,
in every arithmetic model with actual open and one-block induction.
No separate residual truth or minimum hypothesis. -/
theorem cutStatement_internalM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M):
    Holds M Fin.elim0 cutStatement:=
  cutStatement_from_min_internalM M h hi hb (closedMin_internalM M h hi hb)

#print axioms minimum_from_oneBlockM
#print axioms cutStatement_internalM
end
end ATG.GeoCutPVModelMinimum1104
