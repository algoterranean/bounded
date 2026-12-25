import PaperIIIGraphModWitness
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
def MatchRel (M : Model) (h n : M.Num) (X : M.Str) (u v : M.Num) : Prop :=
  (u≠M.zero∧u=v)∨ResidueEdge M h n X u v

def MatchValid (M : Model) (t : M.Num) (E A : M.Str) : Prop :=
  M.le (M.length A) (M.mul (suc M t) (suc M t))∧
  (∀ u,strict M u t→∃ v,strict M M.zero v∧M.le v t∧row M (suc M t) u v A)∧
  (∀ u v,strict M u t→M.le v t→ row M (suc M t) u v A→v≠M.zero∧row M (suc M t) u v E)∧
  (∀ u v w,strict M u t→M.le v t→M.le w t→ row M (suc M t) u v A→ row M (suc M t) u w A→v=w)∧
  (∀ u w v,strict M u t→strict M w t→M.le v t→ row M (suc M t) u v A→ row M (suc M t) w v A→u=w)

def matchRelFormula : Formula :=
  (PaperI.NativeFormula.or
    (PaperI.NativeFormula.and (PaperI.NativeFormula.not (eq (free 0) zero)) (eq (free 0) (free 1)))
    (residueEdgeF (free 2) (free 3) (free 0) (free 1))) 0

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem match_rel_sem (h n u v : M.Num) (X : M.Str) :
    Eval M (rectEnv u v (pairEnv h n)) (fun _=>X) matchRelFormula↔MatchRel M h n X u v := by
  change (u≠M.zero∧u=v)∨Eval M (rectEnv u v (pairEnv h n)) (fun _=>X)
    (residueEdgeF (free 2) (free 3) (free 0) (free 1) 0)↔_
  rw [residue_edge_exact F B S];rfl

theorem match_graph (h n : M.Num) (X : M.Str) :
    ∃ E : M.Str,M.le (M.length E) (M.mul (size M h n) (size M h n))∧
      ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
       (row M (size M h n) u v E↔MatchRel M h n X u v) := by
  obtain ⟨E,hL,hRows⟩:=rect_emit F B S (size M h n) (size M h n)
    (pairEnv h n) (fun _=>X) matchRelFormula
  exact ⟨E,hL,fun u v hu hv=>(hRows u v hu hv).trans (match_rel_sem F B S h n u v X)⟩

def Active (M : Model) (h n u : M.Num) (A : M.Str) : Prop :=
  ¬row M (size M h n) u u A

variable {h n : M.Num} {X E A : M.Str}
variable (K : ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
    (row M (size M h n) u v E↔MatchRel M h n X u v))
variable (P : MatchValid M (target M h n) E A)
include K P

theorem match_source_active : Active M h n M.zero A := by
  intro H
  have hu : strict M M.zero (target M h n) := by
    simpa only [vertex_zero F B S] using vertex_bound F B S h n M.zero M.zero (F.B9 _) ⟨F.B9 _,(F.B1 _).symm⟩
  exact (P.2.2.1 _ _ hu (F.B9 _) H).1 rfl

theorem active_successor {u : M.Num} (hu:strict M u (target M h n)) (hA:Active M h n u A) :
    ∃ v,strict M u v∧M.le v (target M h n)∧row M (size M h n) u v A∧ResidueEdge M h n X u v := by
  obtain ⟨v,hv0,hv,hR⟩:=P.2.1 u hu
  have hE:=(P.2.2.1 _ _ hu hv hR).2
  have hRel:=(K _ _ ((F.B11 _ _).mp hu.1) ((F.B11 _ _).mp hv)).mp hE
  rcases hRel with ⟨_,he⟩|hEdge
  · exact False.elim (hA (he ▸ hR))
  · exact ⟨v,(residue_edge_increases F B S hEdge).1,hv,hR,hEdge⟩

omit K in
theorem active_propagates {u v : M.Num} (hu:strict M u (target M h n))
    (hv:strict M v (target M h n)) (huv:strict M u v)
    (hR:row M (size M h n) u v A) : Active M h n v A := by
  intro hI
  exact huv.2 (P.2.2.2.2 u v v hu hv hv.1 hR hI)

theorem active_layer_step {j r : M.Num} (hj:strict M j n) (hr:strict M r (suc M h))
    (hA:Active M h n (vertex M h j r) A) :
    ∃ w,strict M w (suc M h)∧
      Active M h n (vertex M h (suc M j) w) A∧
      row M (size M h n) (vertex M h j r) (vertex M h (suc M j) w) A∧
      ResidueStep M h j r w X := by
  have hu:=vertex_bound F B S _ _ _ _ hj.1 hr
  obtain ⟨v,huv,_,hR,hE⟩:=active_successor F B S K P hu hA
  obtain ⟨w,hw,he,hS⟩:=residue_edge_live F B S hj hr hE
  subst v
  have hv:=vertex_bound F B S _ _ _ _ (suc_le_of_strict F _ _ hj) hw
  exact ⟨w,hw,active_propagates F B S P hu hv huv hR,hR,hS⟩

theorem last_active_unique {r w : M.Num} (hr:strict M r (suc M h)) (hw:strict M w (suc M h))
    (hR:Active M h n (vertex M h n r) A) (hW:Active M h n (vertex M h n w) A) : r=w := by
  have hu:=vertex_bound F B S h n n r (le_refl F _) hr
  have hv:=vertex_bound F B S h n n w (le_refl F _) hw
  obtain ⟨a,_,_,hA,hE⟩:=active_successor F B S K P hu hR
  obtain ⟨b,_,_,hB,hE'⟩:=active_successor F B S K P hv hW
  have endEq : ∀ {z r' : M.Num},strict M r' (suc M h)→
      ResidueEdge M h n X (vertex M h n r') z→z=target M h n := by
    intro z r' hr' H
    obtain ⟨j,k,_,hk,he,H⟩:=H
    obtain ⟨hJ,hK⟩:=vertex_unique F B S _ _ _ _ _ hr' hk he
    subst j;subst k
    rcases H with ⟨_,hZ⟩|⟨hBad,_⟩
    · exact hZ
    · exact False.elim (hBad.2 rfl)
  rw [endEq hr hE] at hA
  rw [endEq hw hE'] at hB
  exact (vertex_unique F B S _ _ _ _ _ hr hw (P.2.2.2.2 _ _ _ hu hv (le_refl F _) hA hB)).2

def activeF (h n u : PaperI.NativeFormula.E) (A : Nat) : PaperI.NativeFormula.P :=
  PaperI.NativeFormula.not (atRow (succ (targetF h n)) u u A)

def layerActiveFormula : Formula :=
  (existsN (free 1) fun r=>activeF (free 1) (free 2) (vertexF (free 1) (free 0) r) 0) 0

omit K P in
theorem layer_active_sem (j h n : M.Num) (A : M.Str) :
    Eval M (push j (pairEnv h n)) (fun _=>A) layerActiveFormula↔
    ∃ r,M.le r h∧Active M h n (vertex M h j r) A := by
  rfl

theorem every_layer_active (j : M.Num) (hj:M.le j n) :
    ∃ r,M.le r h∧Active M h n (vertex M h j r) A := by
  apply (layer_active_sem F B S _ _ _ _).mp
  apply bounded_induction F B layerActiveFormula (pairEnv h n) (fun _=>A) j
  · apply (layer_active_sem F B S _ _ _ _).mpr
    refine ⟨M.zero,F.B9 _,?_⟩
    rw [vertex_zero F B S]
    exact match_source_active F B S K P
  · intro i hi hIH
    obtain ⟨r,hr,hR⟩:=(layer_active_sem F B S _ _ _ _).mp hIH
    obtain ⟨w,hw,hW,_,_⟩:=active_layer_step F B S K P (strict_le_trans F B S _ _ _ hi hj) ((F.B11 _ _).mp hr) hR
    exact (layer_active_sem F B S _ _ _ _).mpr ⟨w,(F.B11 _ _).mpr hw,hW⟩

#print axioms match_rel_sem
#print axioms match_graph
#print axioms match_source_active
#print axioms active_successor
#print axioms active_propagates
#print axioms active_layer_step
#print axioms last_active_unique
#print axioms layer_active_sem
#print axioms every_layer_active
end
end PaperIII.GraphCert
