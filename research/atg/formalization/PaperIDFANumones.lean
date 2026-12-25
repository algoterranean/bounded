import PaperIDFARect
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section

def counterEdgeFormula (b : Bool) : Formula :=
  if b then (NativeFormula.or (NativeFormula.and (eq (free 0) (free 2)) (eq (free 1) (free 2)))
    (NativeFormula.and (lt (free 0) (free 2)) (eq (free 1) (succ (free 0))))) 0
  else (eq (free 1) (free 0)) 0

def CounterEdge (M : Model) (h u v : M.Num) (b : Bool) : Prop :=
  if b then (u=h∧v=h)∨(strict M u h∧v=suc M u) else v=u

theorem counter_edge_sem (M : Model) (h u v : M.Num) (s : SEnv M) (b : Bool) :
    Eval M (rectEnv u v (fun _=>h)) s (counterEdgeFormula b)↔CounterEdge M h u v b := by
  cases b <;> rfl

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem counter_matrix (h : M.Num) (b : Bool) :
    ∃ E : M.Str,M.le (M.length E) (M.mul (suc M h) (suc M h))∧
      (∀ u,strict M u (suc M h)→OneHot M (suc M h) u E)∧
      ∀ u v,strict M u (suc M h)→strict M v (suc M h)→
      (row M (suc M h) u v E↔CounterEdge M h u v b) := by
  obtain ⟨E,hL,hRows⟩:=rect_emit F B S (suc M h) (suc M h) (fun _=>h) S (counterEdgeFormula b)
  have hEq : ∀ u v,strict M u (suc M h)→strict M v (suc M h)→
      (row M (suc M h) u v E↔CounterEdge M h u v b) := by
    intro u v hu hv;rw [hRows _ _ hu hv,counter_edge_sem]
  refine ⟨E,hL,?_,hEq⟩
  intro u hu
  cases b
  · exact ⟨u,hu,(hEq _ _ hu hu).mpr rfl,fun v hv hV=>(hEq _ _ hu hv).mp hV⟩
  · by_cases he:u=h
    · subst u
      refine ⟨h,hu,(hEq _ _ hu hu).mpr (Or.inl ⟨rfl,rfl⟩),?_⟩
      intro v hv hV
      rcases (hEq _ _ hu hv).mp hV with H|H
      · exact H.2
      · exact False.elim (H.1.2 rfl)
    · have hUh:strict M u h := ⟨(F.B11 _ _).mpr hu,he⟩
      have hNext:strict M (suc M u) (suc M h) := (F.B11 _ _).mp (suc_le_of_strict F _ _ hUh)
      refine ⟨suc M u,hNext,(hEq _ _ hu hNext).mpr (Or.inr ⟨hUh,rfl⟩),?_⟩
      intro v hv hV
      rcases (hEq _ _ hu hv).mp hV with H|H
      · exact False.elim (he H.1)
      · exact H.2

def CountRows (M : Model) (h : M.Num) (X C : M.Str) : Prop :=
  M.le (M.length C) (M.mul (suc M h) (suc M h))∧
  row M (suc M h) M.zero M.zero C∧
  (∀ t,M.le t h→OneHot M (suc M h) t C)∧
  (∀ t u, M.le t h→strict M u (suc M h)→ row M (suc M h) t u C→M.le u t)∧
  ∀ t u v,strict M t h→strict M u (suc M h)→strict M v (suc M h)→
    row M (suc M h) t u C→ row M (suc M h) (suc M t) v C→
    (M.bit t X→v=suc M u)∧(¬M.bit t X→v=u)

def countBoundFormula : Formula :=
  (all (succ (free 1)) fun u=>imp (lt u (succ (free 1)))
    (imp (atRow (succ (free 1)) (free 0) u 0) (le u (free 0)))) 0

omit F B S in
theorem count_bound_sem (M : Model) (t h : M.Num) (C : M.Str) :
    Eval M (push t (fun _=>h)) (fun _=>C) countBoundFormula↔
    ∀ u,strict M u (suc M h)→ row M (suc M h) t u C→M.le u t := by
  simp only [countBoundFormula,all,imp,lt,le,free,atRow,addr,bit,add,mul,succ,one,
    Eval,evalTerm,push,row,suc,strict]
  grind

theorem run_implies_count_rows (R : RUN M) (h : M.Num) (X : M.Str) (hX : M.le (M.length X) h) :
    ∃ C,CountRows M h X C := by
  obtain ⟨D0,hL0,hR0,hE0⟩:=counter_matrix F B S h false
  obtain ⟨D1,hL1,hR1,hE1⟩:=counter_matrix F B S h true
  obtain ⟨A,hA,_⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B .falsum (fun _=>h) S M.zero
  have hZero:strict M M.zero (suc M h) := ⟨F.B9 _,(F.B1 _).symm⟩
  have hV:Valid M (suc M h) M.zero D0 D1 A :=
    ⟨hZero,hL0,hL1,le_trans F B S _ _ _ hA (F.B9 _),fun u hu=>⟨hR0 u hu,hR1 u hu⟩⟩
  obtain ⟨C,H⟩:=R _ _ _ _ _ hV h X hX
  have hBound:∀ t,M.le t h→∀ u,strict M u (suc M h)→ row M (suc M h) t u C→M.le u t := by
    intro t ht
    apply (count_bound_sem M t h C).mp
    apply bounded_induction F B countBoundFormula (fun _=>h) (fun _=>C) t
    · apply (count_bound_sem M M.zero h C).mpr
      intro u hu hU
      have he:=oneHot_equal (H.2.2.1 _ (F.B9 _)) hu hZero hU H.2.1
      exact he ▸ le_refl F _
    · intro i hi hP
      apply (count_bound_sem M (suc M i) h C).mpr
      intro v hv hV
      have hih:=strict_le_trans F B S _ _ _ hi ht
      obtain ⟨u,hu,hU,_⟩:=H.2.2.1 i hih.1
      have hUi: M.le u i := (count_bound_sem M i h C).mp hP u hu hU
      have hT:=H.2.2.2 i hih u hu v hv hU hV
      by_cases hBit:M.bit i X
      · rcases (hE1 _ _ hu hv).mp (hT.1 hBit) with ⟨he,hv'⟩|⟨_,hv'⟩
        · rw [he] at hUi
          exact False.elim (hih.2 (F.B7 _ _ hih.1 hUi))
        · rw [hv'];exact suc_le_suc F _ _ hUi
      · rw [(hE0 _ _ hu hv).mp (hT.2 hBit)]
        exact le_suc F _ _ hUi
  refine ⟨C,H.1,H.2.1,H.2.2.1,fun t u ht hu hU=>hBound t ht u hu hU,?_⟩
  intro t u v ht hu hv huB hvB
  have hT:=H.2.2.2 t ht u hu v hv huB hvB
  have hUt:=hBound t ht.1 u hu huB
  refine ⟨?_,fun hb=>(hE0 _ _ hu hv).mp (hT.2 hb)⟩
  intro hb
  rcases (hE1 _ _ hu hv).mp (hT.1 hb) with ⟨he,_⟩|⟨_,he⟩
  · rw [he] at hUt
    exact False.elim (ht.2 (F.B7 _ _ ht.1 hUt))
  · exact he

#print axioms counter_edge_sem
#print axioms counter_matrix
#print axioms count_bound_sem
#print axioms run_implies_count_rows
end
end PaperI.RelDFA
