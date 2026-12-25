import PaperIPumpingPlacementExists1076

namespace ATG.PaperIPumpingInterval1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingContextShift1075
variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem outside_region (k u v x y z j a h:M.Num)(hi:strict M a h)
    (hn:M.le h (M.add (last M u v x y) z))
    (lam:M.le h u ∨ M.le (last M u v x y) a ∨ (M.le a u∧M.le (last M u v x y) h)):
    Region M k u v x y z M.zero j a h:=by
  have h0:(∀ t:M.Num,M.le M.zero t):=A.B9
  rcases lam with hL|hR|⟨hL,hR⟩
  · apply Or.inl
    refine ⟨rfl,Or.inl ?_⟩
    simp only [InSpan,InPiece,block,zero_add A HV ss]
    exact ⟨⟨h0 _,le_trans A HV ss _ _ _ hi.1 hL⟩,⟨h0 _,hL⟩⟩
  · apply Or.inl
    refine ⟨rfl,Or.inr (Or.inl ?_)⟩
    simp only [InSpan,InPiece,block]
    exact ⟨⟨hR,le_trans A HV ss _ _ _ hi.1 hn⟩,⟨le_trans A HV ss _ _ _ hR hi.1,hn⟩⟩
  · apply Or.inl
    refine ⟨rfl,Or.inr (Or.inr ?_)⟩
    simp only [InSpan,InPiece,block,zero_add A HV ss]
    exact ⟨⟨h0 _,hL⟩,⟨hR,hn⟩⟩

theorem context_region (k u v x y z j a h:M.Num)(hj:strict M j k)(hi:strict M a h)
    (hL:M.le u a)(hR:M.le h (last M u v x y))
    (lam:M.le h (first M u v) ∨ M.le (mid M u v x) a ∨
      (M.le a (first M u v)∧M.le (mid M u v x) h)):
    Region M k u v x y z M.one j a h:=by
  apply Or.inr;apply Or.inl
  refine ⟨rfl,hj,?_⟩
  rcases lam with hh|ha|⟨ha,hh⟩
  · apply Or.inl
    simp only [InSpan,InPiece,block,first]
    exact ⟨⟨hL,le_trans A HV ss _ _ _ hi.1 hh⟩,⟨le_trans A HV ss _ _ _ hL hi.1,hh⟩⟩
  · apply Or.inr;apply Or.inl
    simp only [InSpan,InPiece,block,mid,last]
    exact ⟨⟨ha,le_trans A HV ss _ _ _ hi.1 hR⟩,⟨le_trans A HV ss _ _ _ ha hi.1,hR⟩⟩
  · apply Or.inr;apply Or.inr
    simp only [InSpan,InPiece,block,first,mid,last]
    exact ⟨⟨hL,ha⟩,⟨hh,hR⟩⟩

theorem inner_region (k u v x y z j a h:M.Num)(hi:strict M a h)
    (hL:M.le (first M u v) a)(hR:M.le h (mid M u v x)):
    Region M k u v x y z (nv M 2) j a h:=by
  apply Or.inr;apply Or.inr
  refine ⟨rfl,?_⟩
  simp only [InSpan,InPiece,block,first,mid]
  exact ⟨⟨hL,le_trans A HV ss _ _ _ hi.1 hR⟩,⟨le_trans A HV ss _ _ _ hL hi.1,hR⟩⟩

#print axioms outside_region
#print axioms context_region
#print axioms inner_region
end ATG.PaperIPumpingInterval1076
