import PaperIPumpingDecomposition1076
import PaperIPumpingActualReverse1075

/-! The remaining local proof interface is the seven-field copied parse
    certificate for the already constructed literal repeated word.
    The theorem below discharges all other hypotheses, including choosing
    the grammar-dependent threshold and the repeated-variable pair. -/
namespace ATG.PaperIPumpingForwardAssembly1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNExponent ATGPaperIIIPureBitLength ATGPaperIIICNBareLaws ATGPaperIIICNBarePow
open ATG.PaperIPumpingNumericCode1074 ATG.PaperIPumpingModelParse1073
open ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingFactor1075 ATG.PaperIPumpingDecomposition1076
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingPower1072 ATG.GrammarClosed
open ATG.GrammarClosedTree ATG.GrammarTreeBundle
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- This is solely the local context-copy obligation. The supplied premises
    already pin the actual pair, factor, literal repeat word and its marker.
    It is not the pumping principle or a general language membership oracle. -/
def CopyChecked (M:Model):Prop :=
  ∀ q n N p a o i u v x y z k:M.Num,∀ P F T B W':M.Str,
    Check M q n N P F T B →
    Decomposition M q n N p a o i u v x y z P →
    Marked M n F →
    Marked M (RepLength M k u v x y z) W' →
    Repeat M (RepLength M k u v x y z) k u v x y z F W' →
    ∃ N' P', Check M q (RepLength M k u v x y z) N' P' W' T B

theorem check_node_bound (M:Model)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
    {q n d:M.Num}{P W T B:M.Str}(HC:Check M q n d P W T B):
    M.le d (M.mul (M.add M.one M.one) n) := by
  let F:=basic_facts M HV ss
  have htwo : M.add M.one M.one=nv M 2 := by rw [nv_two F HV ss];rfl
  rw [htwo,← HC.2.1]
  exact le_suc F _ _ (le_refl F _)

theorem EXP_implies_Full_of_copy (M:Model)(HV:Satisfies M V0.Axiom)(ns:NEnv M)(ss:SEnv M)
    (hCopy:CopyChecked M)(hEXP:Holds M ns ss EXP):
    Holds M ns ss Full := by
  let F:=basic_facts M HV ss
  have HT:PowerTotal M ss:=(EXP_semantics M ns ss).mp hEXP
  apply (Pump_semantics M ns ss true).mpr
  intro q w m e z D G W T B hValid
  obtain ⟨cap,hCap⟩:=HT q
  have hPos:= (cn_graphLaws M HV ss).pos _ _ hCap
  let p:=M.add cap cap
  have hp:M.le M.one p:=le_trans F HV ss _ _ _ (one_le_positive F HV ss _ hPos) (F.B8 _ _)
  refine ⟨p,hp,?_⟩
  intro n X P h
  obtain ⟨hn,hMark,hTree⟩:=h
  have hn0:n≠M.zero:=by
    intro h0
    exact (one_positive F HV ss).2 (F.B7 _ _ (h0 ▸ le_trans F HV ss _ _ _ hp hn) (F.B9 _)).symm
  rcases (tree_model M HV q w m e z n D G W T B P X).mp hTree with hempty|⟨N,hN,hC⟩
  · exact False.elim (hn0 hempty.1)
  obtain ⟨a,o,i,u,v,x,y,z',hD⟩:=pumping_decomposition F HV ss hC HT cap hCap hn
  refine ⟨u,v,x,y,z',hD.2.2.2.2.2.2.2.1,?_⟩
  intro k _
  obtain ⟨X',hMark',hRepeat,hNPos⟩:=decomposition_repeat F HV ss hC hD k
  obtain ⟨N',P',hC'⟩:=hCopy q n N p a o i u v x y z' k P X T B X' hC hD hMark hMark' hRepeat
  exact ⟨RepLength M k u v x y z',X',P',hMark',hRepeat,
    (tree_model M HV q w m e z _ D G W T B P' X').mpr
      (Or.inr ⟨N',check_node_bound M HV ss hC',hC'⟩)⟩

theorem actual_pumping_equivalence_of_copy (M:Model)(HV:Satisfies M V0.Axiom)
    (ns:NEnv M)(ss:SEnv M)(hCopy:CopyChecked M):
    (Holds M ns ss EXP ↔ Holds M ns ss Full) ∧
    (Holds M ns ss EXP ↔ Holds M ns ss Once) := by
  refine ⟨⟨EXP_implies_Full_of_copy M HV ns ss hCopy,
    ATG.PaperIPumpingActualReverse1075.Full_implies_EXP M HV ns ss⟩,?_⟩
  exact ⟨fun H=>full_implies_once M ns ss (EXP_implies_Full_of_copy M HV ns ss hCopy H),
    ATG.PaperIPumpingActualReverse1075.Once_implies_EXP M HV ns ss⟩

#print axioms check_node_bound
#print axioms EXP_implies_Full_of_copy
#print axioms actual_pumping_equivalence_of_copy
end
end ATG.PaperIPumpingForwardAssembly1076
