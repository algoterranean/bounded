import PaperIPumpingPlacement1076

namespace ATG.PaperIPumpingInterval1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingContextShift1075
variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

def InPiece (M:Model)(k u v x y z:M.Num)(p:Piece)(a:M.Num):Prop :=
  let B:=block M k u v x y z p
  M.le B.src a ∧ M.le a (M.add B.src B.len)

def InSpan (M:Model)(k u v x y z:M.Num)(p q:Piece)(a h:M.Num):Prop :=
  InPiece M k u v x y z p a ∧ InPiece M k u v x y z q h

def Region (M:Model)(k u v x y z tag j a h:M.Num):Prop :=
  (tag=M.zero ∧
    (InSpan M k u v x y z .prefix .prefix a h ∨
     InSpan M k u v x y z .suffix .suffix a h ∨
     InSpan M k u v x y z .prefix .suffix a h)) ∨
  (tag=M.one ∧ strict M j k ∧
    (InSpan M k u v x y z .left .left a h ∨
     InSpan M k u v x y z .right .right a h ∨
     InSpan M k u v x y z .left .right a h)) ∨
  (tag=nv M 2 ∧ InSpan M k u v x y z .middle .middle a h)

theorem span_create (k u v x y z:M.Num)(p q:Piece)(j r a h:M.Num)
    (hj:strict M j (block M k u v x y z p).copies)
    (hr:strict M r (block M k u v x y z q).copies)
    (H:InSpan M k u v x y z p q a h):
    ∃ a' h',SpanMap M k u v x y z p q j r a h a' h':=by
  obtain ⟨a',ha'⟩:=point_create A HV ss k u v x y z p j a hj H.1.1 H.1.2
  obtain ⟨h',hh'⟩:=point_create A HV ss k u v x y z q r h hr H.2.1 H.2.2
  exact ⟨a',h',ha',hh'⟩

theorem placement_create (k u v x y z tag j a h:M.Num)
    (H:Region M k u v x y z tag j a h):∃a' h',Placement M k u v x y z tag j a h a' h':=by
  have hOne:=one_positive A HV ss
  rcases H with ⟨h0,H|H|H⟩|⟨h1,hj,H⟩|⟨h2,H⟩
  · obtain ⟨a',h',H'⟩:=span_create A HV ss k u v x y z .prefix .prefix M.zero M.zero a h hOne hOne H
    exact ⟨a',h',Or.inl ⟨h0,Or.inl H'⟩⟩
  · obtain ⟨a',h',H'⟩:=span_create A HV ss k u v x y z .suffix .suffix M.zero M.zero a h hOne hOne H
    exact ⟨a',h',Or.inl ⟨h0,Or.inr (Or.inl H')⟩⟩
  · obtain ⟨a',h',H'⟩:=span_create A HV ss k u v x y z .prefix .suffix M.zero M.zero a h hOne hOne H
    exact ⟨a',h',Or.inl ⟨h0,Or.inr (Or.inr H')⟩⟩
  · obtain ⟨r,hr⟩:=(le_difference A HV ss _ _).mp (suc_le_of_strict A _ _ hj)
    have hk:=copy_indices A HV ss k j r hr.symm
    rcases H with H|H|H
    · obtain ⟨a',h',H'⟩:=span_create A HV ss k u v x y z .left .left j j a h hj hj H
      exact ⟨a',h',Or.inr (Or.inl ⟨h1,r,hk.2.1,hr.symm,Or.inl H'⟩)⟩
    · obtain ⟨a',h',H'⟩:=span_create A HV ss k u v x y z .right .right r r a h hk.2 hk.2 H
      exact ⟨a',h',Or.inr (Or.inl ⟨h1,r,hk.2.1,hr.symm,Or.inr (Or.inl H')⟩)⟩
    · obtain ⟨a',h',H'⟩:=span_create A HV ss k u v x y z .left .right j r a h hj hk.2 H
      exact ⟨a',h',Or.inr (Or.inl ⟨h1,r,hk.2.1,hr.symm,Or.inr (Or.inr H')⟩)⟩
  · obtain ⟨a',h',H'⟩:=span_create A HV ss k u v x y z .middle .middle M.zero M.zero a h hOne hOne H
    exact ⟨a',h',Or.inr (Or.inr ⟨h2,H'⟩)⟩

#print axioms span_create
#print axioms placement_create
end ATG.PaperIPumpingInterval1076
