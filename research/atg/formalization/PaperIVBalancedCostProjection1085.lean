import PaperIVBalancedCompare1085
import PaperIVBalancedCmpWF1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1083 PaperIVBalanced1084
noncomputable section
set_option maxHeartbeats 2000000

def costAt (M:Model) (r i g:M.Num) (s:SEnv M) (W:M.Str) : Prop :=
  ∃ v,M.le v r ∧ tableM M r i v (s 4) ∧ M.bit (blockWireM M r g v) W

def costProjectionF : Formula :=
  (existsN (free 1) fun v=>PaperI.NativeFormula.and (table (free 1) (free 0) v 4)
    (bit (blockWire (free 1) (free 2) v) 5)) 0

def withCostAssignment {M:Model} (s:SEnv M) (W:M.Str) : SEnv M :=
  fun j=>if j=5 then W else s j

theorem cost_projection_exact (M:Model) (r g i:M.Num) (s:SEnv M) (W:M.Str) :
    Eval M (push i (pairEnv r g)) (withCostAssignment s W) costProjectionF ↔
    costAt M r i g s W := by
  simp [costProjectionF,costAt,withCostAssignment,table,tableM,index,indexM,dim,
    blockWire,blockWireM,blockPos,blockPosM,existsN,PaperI.NativeFormula.and,bit,free,add,mul,succ,one,
    Eval,evalTerm,push,pairEnv,suc,←and_assoc]

theorem collect_cost_output (M:Model) (HV:Satisfies M V0.Axiom)
    (r w g:M.Num) (s:SEnv M) (W:M.Str) :
    ∃ A:M.Str,M.le (M.length A) w ∧ ∀ i,strict M i w→
      (M.bit i A↔costAt M r i g s W) := by
  obtain ⟨A,hlen,hbit⟩:=comprehension_of_satisfies M HV costProjectionF
    (pairEnv r g) (withCostAssignment s W) w
  exact ⟨A,hlen,fun i hi=>(hbit i hi).trans (cost_projection_exact M r g i s W)⟩

theorem cost_bit_unique (M:Model) (r w i g a:M.Num) (s:SEnv M) (W:M.Str)
    (hw:CostWF M r w s) (hi:strict M i w) (ha:CostBit M r i g a s) :
    costAt M r i g s W↔M.bit a W := by
  obtain ⟨v,hv,hsel,hu⟩:=hw i hi
  obtain ⟨u,hu',hsu,hae⟩:=ha
  have he:=hu u hu' hsu
  subst u
  rw [hae]
  constructor
  · rintro ⟨u,hu',hsel',hb⟩
    have he:=hu u hu' hsel'
    subst u;exact hb
  · intro h
    exact ⟨v,hv,hsel,h⟩

theorem cost_wire_actual (M:Model) (r w i g:M.Num) (s:SEnv M) (W:M.Str)
    (hw:CostWF M r w s) (hi:strict M i w) :
    ∃ a,CostBit M r i g a s ∧ (costAt M r i g s W↔M.bit a W) := by
  obtain ⟨v,hv,hsel,hu⟩:=hw i hi
  let a:=blockWireM M r g v
  have ha:CostBit M r i g a s:=⟨v,hv,hsel,rfl⟩
  exact ⟨a,ha,cost_bit_unique M r w i g a s W hw hi ha⟩

/-- Selected source output bits, not hypothetical input words, permit
the same exact comparator induction in arbitrary V0 models. -/
theorem selected_cost_comparator (M:Model) (HV:Satisfies M V0.Axiom)
    (rp r w:M.Num) (s:SEnv M) (W:M.Str)
    (hWF:CostWF M r w s)
    (hinit:¬M.bit (auxM M rp M.zero M.zero) W)
    (hfinal:¬M.bit (auxM M rp w M.zero) W)
    (hstep:∀ i,strict M i w→∀ a b,
      CostBit M r i (nv M 2) a s→CostBit M r i M.one b s→
      (M.bit (auxM M rp i M.one) W↔Xor (M.bit a W) (M.bit b W)) ∧
      (M.bit (auxM M rp i (nv M 2)) W↔Xor (M.bit b W) (M.bit (auxM M rp i M.zero) W)) ∧
      (M.bit (auxM M rp i (nv M 3)) W↔
        M.bit (auxM M rp i M.one) W ∧ M.bit (auxM M rp i (nv M 2)) W) ∧
      (M.bit (auxM M rp (suc M i) M.zero) W↔
        Xor (M.bit (auxM M rp i M.zero) W) (M.bit (auxM M rp i (nv M 3)) W))) :
    ∃ A B:M.Str,M.le (M.length A) w ∧ M.le (M.length B) w ∧
      (∀ i,strict M i w→(M.bit i A↔costAt M r i (nv M 2) s W) ∧
        (M.bit i B↔costAt M r i M.one s W)) ∧ ¬LexLess M A B w := by
  let F:=basic_facts M HV s
  obtain ⟨A,ha,haExact⟩:=collect_cost_output M HV r w (nv M 2) s W
  obtain ⟨B,hb,hbExact⟩:=collect_cost_output M HV r w M.one s W
  refine ⟨A,B,ha,hb,fun i hi=>⟨haExact i hi,hbExact i hi⟩,?_⟩
  have haddr (i:M.Num) : auxM M rp i M.zero=stateAddr M (suc M rp) i:=by
    unfold auxM stateAddr
    rw [F.B3]
  apply comparator_pinned_nonimproving M HV (suc M rp) w A B W
    (by rw [←haddr];exact hinit) (by rw [←haddr];exact hfinal)
  intro i hi
  obtain ⟨a,ha,heA⟩:=cost_wire_actual M r w i (nv M 2) s W hWF hi
  obtain ⟨b,hb,heB⟩:=cost_wire_actual M r w i M.one s W hWF hi
  obtain ⟨hd,he,hf,hn⟩:=hstep i hi a b ha hb
  have hh := comparator_four_step _ _ _ _ _ _ _ hd he hf hn
  rw [haddr,haddr] at hh
  rw [haExact i hi,hbExact i hi,heA,heB]
  exact hh

end
end ATG.PaperIVBalanced1085
