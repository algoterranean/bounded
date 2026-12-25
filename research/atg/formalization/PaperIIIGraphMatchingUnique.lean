import PaperIIIGraphMatchingCore
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def LayerUnique (M : Model) (h n j : M.Num) (A : M.Str) : Prop :=
  ∀ r w,M.le r h→M.le w h→Active M h n (vertex M h j r) A→
    Active M h n (vertex M h j w) A→ r=w

def layerUniqueF (h n j : E) : P :=
  all h fun r=>all h fun w=>imp (activeF h n (vertexF h j r) 0)
    (imp (activeF h n (vertexF h j w) 0) (eq r w))

def suffixUniqueFormula : Formula :=
  (all (free 2) fun j=>imp (le (free 2) (add j (free 0))) (layerUniqueF (free 1) (free 2) j)) 0

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S
variable {h n : M.Num} {X E A : M.Str}
variable (K : ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
    (row M (size M h n) u v E↔MatchRel M h n X u v))
variable (P : MatchValid M (target M h n) E A)
include K P

omit F B S K P in
theorem suffix_unique_sem (k h n : M.Num) (A : M.Str) :
    Eval M (push k (pairEnv h n)) (fun _=>A) suffixUniqueFormula↔
    ∀ j,M.le j n→M.le n (M.add j k)→ LayerUnique M h n j A := by
  simp only [suffixUniqueFormula,layerUniqueF,activeF,LayerUnique,Active,all,imp,le,eq,free,vertexF,targetF,atRow,addr,bit,add,mul,succ,one,PaperI.NativeFormula.not,Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,vertex,target,size,row,suc]
  grind

theorem earlier_layer_unique {j : M.Num} (hj:strict M j n)
    (H:LayerUnique M h n (suc M j) A) : LayerUnique M h n j A := by
  intro r w hr hw hR hW
  have hr':=(F.B11 _ _).mp hr
  have hw':=(F.B11 _ _).mp hw
  obtain ⟨a,ha,hA,hRA,hS⟩:=active_layer_step F B S K P hj hr' hR
  obtain ⟨b,hb,hB,hWB,hS'⟩:=active_layer_step F B S K P hj hw' hW
  have he:=H a b ((F.B11 _ _).mpr ha) ((F.B11 _ _).mpr hb) hA hB
  subst b
  have hu:=vertex_bound F B S _ _ _ _ hj.1 hr'
  have hv:=vertex_bound F B S _ _ _ _ hj.1 hw'
  have hV:=vertex_bound F B S _ _ _ _ (suc_le_of_strict F _ _ hj) ha
  exact (vertex_unique F B S _ _ _ _ _ hr' hw' (P.2.2.2.2 _ _ _ hu hv hV.1 hRA hWB)).2

theorem all_layers_unique (j : M.Num) (hj:M.le j n) : LayerUnique M h n j A := by
  have H : Eval M (push n (pairEnv h n)) (fun _=>A) suffixUniqueFormula := by
    apply bounded_induction F B suffixUniqueFormula (pairEnv h n) (fun _=>A) n
    · apply (suffix_unique_sem _ _ _ _).mpr
      intro i hi hI
      rw [F.B3] at hI
      have he:=F.B7 _ _ hi hI
      subst i
      intro r w hr hw hR hW
      exact last_active_unique F B S K P ((F.B11 _ _).mp hr) ((F.B11 _ _).mp hw) hR hW
    · intro k hk hIH
      apply (suffix_unique_sem _ _ _ _).mpr
      intro i hi hI
      by_cases he:i=n
      · subst i
        intro r w hr hw hR hW
        exact last_active_unique F B S K P ((F.B11 _ _).mp hr) ((F.B11 _ _).mp hw) hR hW
      · have hi':strict M i n:=⟨hi,he⟩
        apply earlier_layer_unique F B S K P hi'
        apply (suffix_unique_sem _ _ _ _).mp hIH _ (suc_le_of_strict F _ _ hi')
        rw [suc_add F B S,←F.B4]
        exact hI
  apply (suffix_unique_sem _ _ _ _).mp H j hj
  have he:=add_le_add_right F B S M.zero j n (F.B9 _)
  rw [zero_add F B S] at he
  exact he

def activeProjectFormula : Formula :=
  (activeF (free 2) (free 3) (vertexF (free 2) (free 0) (free 1)) 0) 0

omit F B S K P in
theorem active_project_sem (i r h n : M.Num) (A : M.Str) :
    Eval M (rectEnv i r (pairEnv h n)) (fun _=>A) activeProjectFormula↔
    Active M h n (vertex M h i r) A := Iff.rfl

theorem active_project_rows :
    ∃ Z : M.Str,M.le (M.length Z) (target M h n)∧
      row M (suc M h) M.zero M.zero Z∧
      (∀ i,M.le i n→OneHot M (suc M h) i Z)∧
      ∀ i r w,strict M i n→strict M r (suc M h)→strict M w (suc M h)→
        row M (suc M h) i r Z→ row M (suc M h) (suc M i) w Z→ResidueStep M h i r w X := by
  obtain ⟨Z,hL,hRows⟩:=rect_emit F B S (suc M n) (suc M h) (pairEnv h n) (fun _=>A) activeProjectFormula
  have hEq : ∀ i r,M.le i n→strict M r (suc M h)→
      (row M (suc M h) i r Z↔Active M h n (vertex M h i r) A) := by
    intro i r hi hr
    rw [hRows _ _ ((F.B11 _ _).mp hi) hr,active_project_sem]
  have hR0 : row M (suc M h) M.zero M.zero Z := by
    apply (hEq _ _ (F.B9 _) ⟨F.B9 _,(F.B1 _).symm⟩).mpr
    rw [vertex_zero F B S]
    exact match_source_active F B S K P
  have hOH : ∀ i,M.le i n→OneHot M (suc M h) i Z := by
    intro i hi
    obtain ⟨r,hr,hR⟩:=every_layer_active F B S K P i hi
    have hr':=(F.B11 _ _).mp hr
    refine ⟨r,hr',(hEq _ _ hi hr').mpr hR,?_⟩
    intro v hv hV
    exact all_layers_unique F B S K P i hi v r ((F.B11 _ _).mpr hv) hr ((hEq _ _ hi hv).mp hV) hR
  refine ⟨Z,hL,hR0,hOH,?_⟩
  intro i r w hi hr hw hR hW
  have hi' := suc_le_of_strict F _ _ hi
  obtain ⟨z,hz,hA,_,hS⟩:=active_layer_step F B S K P hi hr ((hEq _ _ hi.1 hr).mp hR)
  have he:=all_layers_unique F B S K P (suc M i) hi' z w ((F.B11 _ _).mpr hz) ((F.B11 _ _).mpr hw) hA ((hEq _ _ hi' hw).mp hW)
  exact he ▸ hS

#print axioms suffix_unique_sem
#print axioms earlier_layer_unique
#print axioms all_layers_unique
#print axioms active_project_sem
#print axioms active_project_rows
end
end PaperIII.GraphCert
