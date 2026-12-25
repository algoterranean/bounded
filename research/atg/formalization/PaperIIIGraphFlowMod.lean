import PaperIIIGraphFlowResidue
import PaperIDFAModRun
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def flowProjectFormula : Formula :=
  flowActiveF (succ (targetF (free 2) (free 3))) (vertexF (free 2) (free 0) (free 1)) 0 0

theorem flow_project_sem (M : Model) (i r h n : M.Num) (A : M.Str) :
    Eval M (rectEnv i r (pairEnv h n)) (fun _=>A) flowProjectFormula↔
    FlowActive M (size M h n) (vertex M h i r) A := by
  simp only [flowProjectFormula,flowActiveF,FlowActive,existsN,PaperI.NativeFormula.and,lt,atRow,addr,bit,free,succ,one,
    vertexF,targetF,add,mul,Eval,evalTerm,push,pairEnv,rectEnv,if_true,if_false,Nat.one_ne_zero,vertex,target,size,row,suc,strict]
  grind

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem flow_project_rows {h n : M.Num} {X E A : M.Str}
    (K:∀ u v,strict M u (size M h n)→strict M v (size M h n)→
      (row M (size M h n) u v E↔ResidueEdge M h n X u v))
    (P:FlowSupport M (size M h n) M.zero (target M h n) E A) :
    ∃ Z : M.Str,M.le (M.length Z) (target M h n)∧
      row M (suc M h) M.zero M.zero Z∧
      (∀ i,M.le i n→OneHot M (suc M h) i Z)∧
      ∀ i r w,strict M i n→strict M r (suc M h)→strict M w (suc M h)→
        row M (suc M h) i r Z→ row M (suc M h) (suc M i) w Z→ResidueStep M h i r w X := by
  obtain ⟨Z,hL,hRows⟩:=rect_emit F B S (suc M n) (suc M h) (pairEnv h n) (fun _=>A) flowProjectFormula
  have hEq : ∀ i r,M.le i n→strict M r (suc M h)→
      (row M (suc M h) i r Z↔FlowActive M (size M h n) (vertex M h i r) A) := by
    intro i r hi hr;rw [hRows _ _ ((F.B11 _ _).mp hi) hr,flow_project_sem]
  have hR0:row M (suc M h) M.zero M.zero Z := by
    apply (hEq _ _ (F.B9 _) ⟨F.B9 _,(F.B1 _).symm⟩).mpr
    rw [vertex_zero F B S];exact P.2.1
  have hOH : ∀ i,M.le i n→OneHot M (suc M h) i Z := by
    intro i hi
    obtain ⟨r,hr,hR,hU⟩:=every_flow_layer F B S K P hi
    exact ⟨r,(F.B11 _ _).mp hr,(hEq _ _ hi ((F.B11 _ _).mp hr)).mpr hR,
      fun v hv hV=>hU _ ((F.B11 _ _).mpr hv) ((hEq _ _ hi hv).mp hV)⟩
  refine ⟨Z,hL,hR0,hOH,?_⟩
  intro i r w hi hr hw hR hW
  have hR':=(hEq _ _ hi.1 hr).mp hR
  have hW':=(hEq _ _ (suc_le_of_strict F _ _ hi) hw).mp hW
  obtain ⟨v,hv,hV⟩:=hR'
  have hu:=vertex_size_bound F B S _ _ _ _ hi.1 hr
  have hE:=flow_edge_real F B S K P hu hv hV
  obtain ⟨z,hz,he,hStep⟩:=residue_edge_live F B S hi hr hE
  subst v
  have hi':=suc_le_of_strict F _ _ hi
  have hZT:=vertex_bound F B S _ _ _ _ hi' hz
  have hZ0:vertex M h (suc M i) z≠M.zero:=by
    intro he
    have hLt:=(residue_edge_increases F B S hE).1
    rw [he] at hLt;exact hLt.2 (F.B7 _ _ hLt.1 (F.B9 _))
  have hZactive:=(P.2.2 _ hv hZ0 hZT.2).mpr ⟨_,hu,hV⟩
  obtain ⟨a,ha,hA,hUni⟩:=every_flow_layer F B S K P hi'
  have heZ:=hUni z ((F.B11 _ _).mpr hz) hZactive
  have heW:=hUni w ((F.B11 _ _).mpr hw) hW'
  exact (heZ.trans heW.symm) ▸ hStep

theorem flow_to_mod {q : Nat} (hq:0<q) {n : M.Num} {X G A : M.Str}
    (K : ∀ u v,strict M u (size M (nv M (q-1)) n)→strict M v (size M (nv M (q-1)) n)→
      (row M (size M (nv M (q-1)) n) u v G↔ResidueEdge M (nv M (q-1)) n X u v))
    (P:FlowSupport M (size M (nv M (q-1)) n) M.zero (target M (nv M (q-1)) n) G A) :
    ∃ Z,ModSem M q n X Z := by
  let h:=nv M (q-1)
  let m:=nv M q
  have hm:suc M h=m := by
    unfold h m
    rw [←nv_suc,show q-1+1=q by omega]
  obtain ⟨C,hC,h0,hOH,hStep⟩:=flow_project_rows F B S K P
  obtain ⟨Z,hZ,hMark,hBits⟩:=mark_record F B S (area M n q) C
  have hEq : ∀ i,M.le i n→∀ a,a<q→
      (M.bit (index M i q a) Z↔row M (suc M h) i (nv M a) C) := by
    intro i hi a ha
    have hBound:=rect_inside_general F B S i n (nv M a) m hi (nv_strict F a q ha)
    change M.bit (M.add (M.mul i m) (nv M a)) Z↔M.bit (M.add (M.mul i (suc M h)) (nv M a)) C
    rw [hm,hBits _ hBound]
  refine ⟨Z,hZ,hMark,?_,?_,?_⟩
  · exact (hEq _ (F.B9 _) _ hq).mpr h0
  · intro i hi
    obtain ⟨a,ha,hA,hU⟩:=hOH i hi
    rw [hm] at ha
    obtain ⟨k,hk,he⟩:=numeral_strict_exhaust F a q ha
    subst a
    refine ⟨k,hk,?_⟩
    intro z hz
    rw [hEq _ hi _ hz]
    have hK:strict M (nv M k) (suc M h) := by rw [hm];exact nv_strict F _ _ hk
    have hZ':strict M (nv M z) (suc M h) := by rw [hm];exact nv_strict F _ _ hz
    exact (oneHot_row_iff (hOH i hi) hK hA _ hZ').trans
      ⟨fun he=>(numeral_eq F z k).mp he |>.symm,fun he=>(numeral_eq F z k).mpr he.symm⟩
  · intro i hi a ha c hc hA hC
    have ha':strict M (nv M a) (suc M h) := by rw [hm];exact nv_strict F _ _ ha
    have hc':strict M (nv M c) (suc M h) := by rw [hm];exact nv_strict F _ _ hc
    have hA':= (hEq _ hi.1 _ ha).mp hA
    have hC':= (hEq _ (suc_le_of_strict F _ _ hi) _ hc).mp hC
    have he:=hStep _ _ _ hi ha' hc' hA' hC'
    rcases he with ⟨hX,hE⟩|⟨hN,hE⟩
    · refine ⟨fun _=>?_,fun h=>False.elim (h hX)⟩
      rcases hE with ⟨he,hc0⟩|⟨hlt,he⟩
      · have e:a=q-1 := (numeral_eq F _ _).mp he
        have e0:c=0 := (numeral_eq F _ _).mp hc0
        rw [e,show q-1+1=q by omega,Nat.mod_self,e0]
      · have haL:a<q-1 := (numeral_lt F _ _).mp hlt
        have e:c=a+1 := (numeral_eq F _ _).mp he
        rw [Nat.mod_eq_of_lt (by omega),e]
    · exact ⟨fun h=>False.elim (hN h),fun _=>(numeral_eq F _ _).mp hE⟩

#print axioms flow_project_sem
#print axioms flow_project_rows
#print axioms flow_to_mod
end
end PaperIII.GraphCert
