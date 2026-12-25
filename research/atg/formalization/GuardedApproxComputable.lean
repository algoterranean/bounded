import GuardedApproximationCuts
set_option maxHeartbeats 150000
namespace ATG.GuardedResourcePrograms
noncomputable section
abbrev PairNat := Nat × Nat
abbrev ApproxArg := PairNat × Nat
abbrev ApproxData := PairNat × PairNat

theorem approx_data_comp (f : Nat → PairNat) (hf : Computable f) :
    Computable (fun z : ApproxArg => (z.1,f z.2)) := by
  have hs : Computable (@Prod.snd PairNat Nat) := Computable.snd
  have hp : Computable (fun z : ApproxArg => f z.2) :=
    @Computable.comp ApproxArg Nat PairNat _ _ _ f Prod.snd hf hs
  have hg : Computable (@Prod.fst PairNat Nat) := Computable.fst
  exact @Computable.pair ApproxArg PairNat PairNat _ _ _ Prod.fst (fun z => f z.2) hg hp

theorem approx_lower_comp (f : Nat → PairNat) (hf : Computable f) :
    Computable₂ (fun ad k => approxLowerTest ad (f k)) := by
  have harg := approx_data_comp f hf
  have hb : Computable (fun z : ApproxData => approxLowerTest z.1 z.2) := approxLowerTest_prim.to_comp
  exact @Computable.comp ApproxArg ApproxData (Option Nat) _ _ _ (fun z=>approxLowerTest z.1 z.2) (fun z=>(z.1,f z.2)) hb harg

theorem approx_upper_comp (f : Nat → PairNat) (hf : Computable f) :
    Computable₂ (fun ad k => approxUpperTest ad (f k) k) := by
  have harg := approx_data_comp f hf
  have hs : Computable (@Prod.snd PairNat Nat) := Computable.snd
  have hj : Computable (fun z : ApproxArg => ((z.1,f z.2),z.2)) :=
    @Computable.pair ApproxArg ApproxData Nat _ _ _ (fun z => (z.1,f z.2)) Prod.snd harg hs
  have hb : Computable (fun z : ApproxData × Nat => approxUpperTest z.1.1 z.1.2 z.2) := approxUpperTest_prim.to_comp
  exact @Computable.comp ApproxArg (ApproxData × Nat) (Option Nat) _ _ _ 
    (fun z=>approxUpperTest z.1.1 z.1.2 z.2) (fun z=>((z.1,f z.2),z.2)) hb hj

theorem computable_complementary_cuts {x : ℝ} (h : ComputableParetoReal x) :
    CEParetoCut (1-x) ∧ CEParetoCut x := by
  obtain ⟨f,hf,hbound⟩ := h
  constructor
  · exact ⟨(fun ad : PairNat => Nat.rfindOpt (fun k => approxUpperTest ad (f k) k)),
      Partrec.rfindOpt (approx_upper_comp f hf), approxUpper_dom f hbound⟩
  · exact ⟨(fun ad : PairNat => Nat.rfindOpt (fun k => approxLowerTest ad (f k))),
      Partrec.rfindOpt (approx_lower_comp f hf), approxLower_dom f hbound⟩

theorem paretoReal_iff_complementary_cuts {x : ℝ} (hx : 0<x) (hx1 : x<1) :
    ComputableParetoReal x ↔ CEParetoCut (1-x) ∧ CEParetoCut x :=
  ⟨computable_complementary_cuts,fun ⟨h₁,h₂⟩=>complementary_cuts_computable hx hx1 h₁ h₂⟩

#print axioms approx_data_comp
#print axioms approx_lower_comp
#print axioms approx_upper_comp
#print axioms computable_complementary_cuts
#print axioms paretoReal_iff_complementary_cuts
end
end ATG.GuardedResourcePrograms
