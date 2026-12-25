import PaperIIIGraphPathExtraction
import PaperIDFAModRun
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000

def pathProjectFormula : Formula :=
  (atRow (succ (targetF (free 2) (free 3))) (free 0) (vertexF (free 2) (free 0) (free 1)) 0) 0

theorem path_project_sem (M : Model) (h n i r : M.Num) (H : M.Str) :
    Eval M (rectEnv i r (pairEnv h n)) (fun _=>H) pathProjectFormula↔
    row M (size M h n) i (vertex M h i r) H := Iff.rfl

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem path_project_rows {h n l : M.Num} {X G H : M.Str} {b : Bool}
    (E : ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
      (row M (size M h n) u v G↔LayerRelation M h n X u v b))
    (P:SimplePath M (size M h n) M.zero (target M h n) l G H) :
    ∃ Z : M.Str,M.le (M.length Z) (target M h n)∧
      row M (suc M h) M.zero M.zero Z∧
      (∀ i,M.le i n→OneHot M (suc M h) i Z)∧
      ∀ i r w,strict M i n→strict M r (suc M h)→strict M w (suc M h)→
        row M (suc M h) i r Z→ row M (suc M h) (suc M i) w Z→ResidueStep M h i r w X := by
  have hnL := path_length_above F B S E P
  obtain ⟨Z,hL,hRows⟩:=rect_emit F B S (suc M n) (suc M h) (pairEnv h n) (fun _=>H) pathProjectFormula
  have hEq : ∀ i r,M.le i n→strict M r (suc M h)→
      (row M (suc M h) i r Z↔row M (size M h n) i (vertex M h i r) H) := by
    intro i r hi hr
    rw [hRows _ _ ((F.B11 _ _).mp hi) hr,path_project_sem]
  have hR0 : row M (suc M h) M.zero M.zero Z := by
    apply (hEq _ _ (F.B9 _) ⟨F.B9 _,(F.B1 _).symm⟩).mpr
    rw [vertex_zero F B S];exact P.2.2.1
  have hPrefix : ∀ i,M.le i n→PrefixInv M h n i X H :=
    fun i hi=>path_prefix F B S E P i hi (le_trans F B S _ _ _ hi hnL.1)
  have hOH : ∀ i,M.le i n→OneHot M (suc M h) i Z := by
    intro i hi
    obtain ⟨r,hr,hR,_⟩:=hPrefix i hi
    have hr' := (F.B11 _ _).mp hr
    refine ⟨r,hr',(hEq _ _ hi hr').mpr hR,?_⟩
    intro v hv hV
    have hV':=(hEq _ _ hi hv).mp hV
    have hiL:=le_trans F B S _ _ _ hi hnL.1
    have he:=oneHot_equal (P.2.2.2.2.1 _ hiL)
      (vertex_size_bound F B S _ _ _ _ hi hv) (vertex_size_bound F B S _ _ _ _ hi hr') hV' hR
    exact (vertex_unique F B S _ _ _ _ _ hv hr' he).2
  refine ⟨Z,hL,hR0,hOH,?_⟩
  intro i r w hi hr hw hR hW
  have hiNext:=suc_le_of_strict F _ _ hi
  have hiL:=strict_le_trans F B S _ _ _ hi hnL.1
  have hR':=(hEq _ _ hi.1 hr).mp hR
  have hW':=(hEq _ _ hiNext hw).mp hW
  obtain ⟨v,hv,hV,hLink⟩:=hPrefix i hi.1
  have hv':=(F.B11 _ _).mp hv
  have he:=oneHot_equal (P.2.2.2.2.1 _ hiL.1)
    (vertex_size_bound F B S _ _ _ _ hi.1 hr) (vertex_size_bound F B S _ _ _ _ hi.1 hv') hR' hV
  have hrEq: r=v := (vertex_unique F B S _ _ _ _ _ hr hv' he).2
  subst v
  have hEdge:=path_forward_edge F B S E P hi hiL ((F.B11 _ _).mpr hr) hR' hLink
    (vertex_size_bound F B S _ _ _ _ hiNext hw) hW'
  obtain ⟨z,hz,he',hStep⟩:=residue_edge_live F B S hi hr hEdge
  have heW:= (vertex_unique F B S _ _ _ _ _ hw hz he').2
  subst z
  exact hStep

theorem path_to_mod {q : Nat} (hq:0<q) {n l : M.Num} {X G H : M.Str} {b : Bool}
    (E : ∀ u v,strict M u (size M (nv M (q-1)) n)→strict M v (size M (nv M (q-1)) n)→
      (row M (size M (nv M (q-1)) n) u v G↔LayerRelation M (nv M (q-1)) n X u v b))
    (P:SimplePath M (size M (nv M (q-1)) n) M.zero (target M (nv M (q-1)) n) l G H) :
    ∃ Z,ModSem M q n X Z := by
  let h:=nv M (q-1)
  let m:=nv M q
  have hm:suc M h=m := by
    unfold h m
    rw [←nv_suc,show q-1+1=q by omega]
  obtain ⟨C,hC,h0,hOH,hStep⟩:=path_project_rows F B S E P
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

omit F B S in
theorem path_or_cut_implies_mod (M : Model) (B : Satisfies M V0.Axiom) (q : Nat) (hq:0<q)
    (b : Bool) (P:PathOrCut M b) (n : NEnv M) (s : SEnv M) :
    Holds M n s (ATGPaperIIIModTheory.MOD q) := by
  let F:=basic_facts M B s
  let h:=nv M (q-1)
  obtain ⟨G,hG,hEq⟩:=residue_graph F B s h (n 0) (s 0) b
  rcases P _ _ _ G hG with ⟨l,H,hP⟩|⟨C,hC⟩
  · obtain ⟨Z,hZ⟩:=path_to_mod F B s hq hEq hP
    refine ⟨Z,?_⟩
    change Eval M n (push Z s) (ATGPaperIIIModTheory.modMatrix q)
    rw [ATGPaperIIIModTheory.modMatrix,eval_subBound]
    exact (mod_semantics F q hq _ _).mpr hZ
  · exact False.elim (no_layer_cut F B s hEq hC)

#print axioms path_project_sem
#print axioms path_project_rows
#print axioms path_to_mod
#print axioms path_or_cut_implies_mod
end
end PaperIII.GraphCert
