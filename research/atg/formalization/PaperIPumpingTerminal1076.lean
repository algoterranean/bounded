import PaperIPumpingRegionOrigin1076

namespace ATG.PaperIPumpingInterval1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingContextShift1075
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingCopyOrigin1075
open ATG.PaperIPumpingCopyDense1075 ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingPartition1075

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem placement_terminal (n k u v x y z tag j a h a' h':M.Num)(F W:M.Str)
    (H:Placement M k u v x y z tag j a h a' h')
    (hw:Repeat M n k u v x y z F W)(ht:h=suc M a)
    (hO:strict M u (last M u v x y))(hI:strict M (first M u v) (mid M u v x))
    (notOuter:tag=M.zero→¬(M.le u a∧M.le h (last M u v x y)))
    (notInner:tag=M.one→¬(M.le (first M u v) a∧M.le h (mid M u v x))):
    h'=suc M a' ∧ (M.bit a' W↔M.bit a F):=by
  rcases H with ⟨h0,H|H|H⟩|⟨h1,r,hr,hKr,H|H|H⟩|⟨h2,H⟩
  · exact same_piece_terminal A HV ss n k u v x y z .prefix M.zero a h a' h' F W hw H ht
  · exact same_piece_terminal A HV ss n k u v x y z .suffix M.zero a h a' h' F W hw H ht
  · have hl:= (point_source A HV ss k u v x y z .prefix M.zero a a' H.1).2
    simp only [block,zero_add A HV ss] at hl
    have hh:= (point_source A HV ss k u v x y z .suffix M.zero h h' H.2).1
    have hp:a≠u∨h≠last M u v x y:=by
      by_contra hn
      push_neg at hn
      exact notOuter h0 ⟨hn.1.symm ▸ le_refl A _,hn.2.symm ▸ le_refl A _⟩
    exact False.elim (not_terminal_containing A HV ss a h u (last M u v x y) hO hl hh hp ht)
  · exact same_piece_terminal A HV ss n k u v x y z .left j a h a' h' F W hw H ht
  · exact same_piece_terminal A HV ss n k u v x y z .right r a h a' h' F W hw H ht
  · have hl:= (point_source A HV ss k u v x y z .left j a a' H.1).2
    have hh:= (point_source A HV ss k u v x y z .right r h h' H.2).1
    have hp:a≠first M u v∨h≠mid M u v x:=by
      by_contra hn
      push_neg at hn
      exact notInner h1 ⟨hn.1.symm ▸ le_refl A _,hn.2.symm ▸ le_refl A _⟩
    exact False.elim (not_terminal_containing A HV ss a h (first M u v) (mid M u v x) hI hl hh hp ht)
  · exact same_piece_terminal A HV ss n k u v x y z .middle M.zero a h a' h' F W hw H ht

theorem terminal_rule_transport (r a a' l:M.Num)(F W T:M.Str)
    (hb:M.bit a' W↔M.bit a F)
    (H:(M.bit a F∧M.bit (ATG.GuardedResourcePrograms.pairM M l M.one) T)∨
       (¬M.bit a F∧M.bit (ATG.GuardedResourcePrograms.pairM M l M.zero) T)):
    (M.bit a' W∧M.bit (ATG.GuardedResourcePrograms.pairM M l M.one) T)∨
       (¬M.bit a' W∧M.bit (ATG.GuardedResourcePrograms.pairM M l M.zero) T) :=by
  rcases H with ⟨H,hR⟩|⟨H,hR⟩
  · exact Or.inl ⟨hb.mpr H,hR⟩
  · exact Or.inr ⟨fun hp=>H (hb.mp hp),hR⟩

#print axioms placement_terminal
#print axioms terminal_rule_transport
end ATG.PaperIPumpingInterval1076
