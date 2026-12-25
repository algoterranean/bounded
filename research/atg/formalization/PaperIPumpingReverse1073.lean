import PaperIPumpingTables1073

/-! Remaining exact interface for the reverse direction of the pumping
reversal. The only premises beyond bare V0 and Once are the physical
grammar bundle generator and genuine positive heap parse constructor.
All numerical/model reasoning after those constructions is discharged. -/
namespace ATG.PaperIPumpingReverse1073
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarClosed ATG.GrammarTreeBundle
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingPower1072 ATG.PaperIPumpingCut1072
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073 ATG.PaperIPumpingTables1073
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBareLaws
open ATGPaperIIICNBare ATGPaperIIICNBareRecords

/-- Existence of the actual literal bundle and matching projected rule
tables, together with bounded construction of the genuine parse for any
available power with exponent below J. Not supplied by this module. -/
def UniformDoubling (M : Model) : Prop :=
  ∀ J : M.Num,M.le M.one J→
    ∃ q w m e z : M.Num,∃ D G W T B : M.Str,
      Valid M q w m e z D G W T B ∧
      DoublingTables M T B ∧
      (∀ a t,M.bit (ATG.GuardedResourcePrograms.pairM M a t) T↔termRule M a t) ∧
      (∀ a b c,M.bit (idxM M a b c) B↔binRule M J a b c) ∧
      ∀ (ss : SEnv M) (j n : M.Num), strict M j J→Rel M cnExp ss j n→
        ∀ X : M.Str,Marked M n X→(∀ i,strict M i n→¬M.bit i X)→
          ∃ P, Eval M (N M q w m e z n) (S M D G W T B P X) tree

theorem doubling_parse_power (M : Model) (HV : Satisfies M V0.Axiom)
    (ss : SEnv M) (q w m e z n : M.Num) (D G W T B P X : M.Str)
    (ht : DoublingTables M T B) (hn : strict M M.zero n)
    (hp : Eval M (N M q w m e z n) (S M D G W T B P X) tree) :
    ∃ h,Rel M cnExp ss h n := by
  rcases (tree_model M HV q w m e z n D G W T B P X).mp hp with ⟨h0,_⟩|⟨N,_,hcheck⟩
  · exact False.elim (hn.2 h0.symm)
  · obtain ⟨h,hg⟩ := root_span_power M HV q n N P X T B hcheck ht
    exact ⟨h,(rel_env M cnExp cnExp_scoped _ ss h n).mp hg⟩

theorem Once_implies_EXP_of_uniform_bundles (M : Model) (HV : Satisfies M V0.Axiom)
    (ns : NEnv M) (ss : SEnv M) (HG : UniformDoubling M) :
    Holds M ns ss Once→Holds M ns ss EXP := by
  let A:=basic_facts M HV ss
  intro H
  have hpump := (Pump_semantics M ns ss false).mp H
  apply (EXP_semantics M ns ss).mpr
  intro J
  by_cases h0 : J=M.zero
  · exact ⟨M.one,h0.symm ▸ cn_zero M ss⟩
  have hJp : strict M M.zero J := ⟨A.B9 _,Ne.symm h0⟩
  obtain ⟨q,w,m,e,z,D,G,W,T,B,hvalid,hTables,hT,hB,hheap⟩ := HG J (one_le_positive A HV ss _ hJp)
  obtain ⟨p,hp,hth⟩ := hpump q w m e z D G W T B hvalid
  obtain ⟨j,n,hn,hpn,_⟩ := next_power M HV ss p hp
  by_cases hj : M.le J j
  · obtain ⟨v,_,hv⟩ := next_power_descent M HV ss j n J hn hj
    exact ⟨v,hv⟩
  · exfalso
    have hlt : strict M j J := by
      rcases A.B10 j J with h|h
      · exact ⟨h,fun he=>hj (he ▸ le_refl A _)⟩
      · exact False.elim (hj h)
    obtain ⟨X,hX,hXzero⟩ := marked_zero M HV ss n
    obtain ⟨P,hP⟩ := hheap ss j n hlt hn X hX hXzero
    obtain ⟨u,v,x,y,z',hf,hr⟩ := hth n X P ⟨hpn.1,hX,hP⟩
    obtain ⟨n',X',P',hX',hrepeated,hParse⟩ := hr (M.add M.one M.one) (Or.inr rfl)
    obtain ⟨he,hd,hdp⟩ := repeat2_length M HV ss n p u v x y z' n' X X' hf hrepeated
    have hnPos := (cn_image_pow2 A HV ss j n hn).1
    have hplus : strict M n n' := by
      rw [he]
      have h := add_strict_left A HV ss M.zero (M.add v y) n hd
      rwa [A.B3] at h
    have hPos := strict_le_trans A HV ss _ _ _ hnPos hplus.1
    obtain ⟨j',hNew⟩ := doubling_parse_power M HV ss q w m e z n' D G W T B P' X' hTables hPos hParse
    exact pumped_between_impossible M HV ss j n p (M.add v y) hn hpn hd hdp
      (he ▸ cn_image_pow2 A HV ss j' n' hNew)

theorem Full_implies_EXP_of_uniform_bundles (M : Model) (HV : Satisfies M V0.Axiom)
    (ns : NEnv M) (ss : SEnv M) (HG : UniformDoubling M) :
    Holds M ns ss Full→Holds M ns ss EXP :=
  fun H=>Once_implies_EXP_of_uniform_bundles M HV ns ss HG (full_implies_once M ns ss H)

#print axioms doubling_parse_power
#print axioms Once_implies_EXP_of_uniform_bundles
#print axioms Full_implies_EXP_of_uniform_bundles
end ATG.PaperIPumpingReverse1073
