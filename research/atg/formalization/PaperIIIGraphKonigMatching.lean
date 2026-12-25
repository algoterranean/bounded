import PaperIIIGraphKonigLower
import PaperIIIGraphMatchingMod
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def PartialMatching (M : Model) (t k : M.Num) (E U A : M.Str) : Prop :=
  Ordered M (suc M t) k U∧
  (∀ u,strict M u (suc M t)→Member M (suc M t) k u U→strict M u t)∧
  M.le (M.length A) (M.mul (suc M t) (suc M t))∧
  (∀ u,strict M u t→Member M (suc M t) k u U→∃ v,strict M M.zero v∧M.le v t∧row M (suc M t) u v A)∧
  (∀ u v,strict M u t→M.le v t→ row M (suc M t) u v A→
    Member M (suc M t) k u U∧v≠M.zero∧row M (suc M t) u v E)∧
  (∀ u v w,strict M u t→M.le v t→M.le w t→ row M (suc M t) u v A→ row M (suc M t) u w A→ v=w)∧
  (∀ u w v,strict M u t→strict M w t→M.le v t→ row M (suc M t) u v A→ row M (suc M t) w v A→ u=w)

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem partial_matching_bound {t k : M.Num} {E U A : M.Str}
    (P:PartialMatching M t k E U A) : M.le k t := by
  obtain ⟨V,hV,hEq⟩:=ordered_identity F B S (suc M t) t (F.B8 _ _)
  exact ordered_in_length F B S P.1 hV (fun u hu hU=>(hEq _ hu).mpr (P.2.1 _ hu hU))

theorem partial_matching_exhausts {t : M.Num} {E U A : M.Str}
    (P:PartialMatching M t t E U A) : MatchValid M t E A := by
  obtain ⟨V,hV,hEq⟩:=ordered_identity F B S (suc M t) t (F.B8 _ _)
  have hIn : OrderedIn M (suc M t) t t U V:=fun u hu hU=>(hEq _ hu).mpr (P.2.1 _ hu hU)
  have hBack:=ordered_equal_members F B S P.1 hV hIn
  refine ⟨P.2.2.1,?_,?_,P.2.2.2.2.2.1,P.2.2.2.2.2.2⟩
  · intro u hu
    have hu':strict M u (suc M t):=(F.B11 _ _).mp hu.1
    exact P.2.2.2.1 _ hu (hBack _ hu' ((hEq _ hu').mpr hu))
  · intro u v hu hv hR
    exact (P.2.2.2.2.1 _ _ hu hv hR).2

theorem matching_cover_to_mod {q : Nat} (hq:0<q) {n k : M.Num} {X G U A C : M.Str}
    (K : ∀ u v,strict M u (size M (nv M (q-1)) n)→strict M v (size M (nv M (q-1)) n)→
      (row M (size M (nv M (q-1)) n) u v G↔MatchRel M (nv M (q-1)) n X u v))
    (P:PartialMatching M (target M (nv M (q-1)) n) k G U A)
    (H:Cover M (target M (nv M (q-1)) n) k G C) :
    ∃ Z,ModSem M q n X Z := by
  have he:=F.B7 _ _ (partial_matching_bound F B S P) (residue_cover_lower F B S K H)
  subst k
  exact matching_to_mod F B S hq K (partial_matching_exhausts F B S P)

#print axioms partial_matching_bound
#print axioms partial_matching_exhausts
#print axioms matching_cover_to_mod
end
end PaperIII.GraphCert
