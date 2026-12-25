import PaperIPumpingLargerStep1075
namespace ATG.PaperIPumpingLarger1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073 ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (H : Check M q n N P W T B)
include H

theorem span_len_at {j i k d : M.Num} (hj:strict M j N)
    (hS:Span M (capM M q n N) P j i k) (hD:SpanLen M (capM M q n N) P j d) :
    M.add i d=k := by
  obtain ⟨i',k',hS',he⟩:=hD
  have heI:=field_unique' F HV S H hj 1 (by decide) hS.1 hS'.1
  have heK:=field_unique' F HV S H hj 2 (by decide) hS.2 hS'.2
  subst i';subst k';exact he

theorem leaf_len_one {j d : M.Num} (hj:strict M j N)
    (hL:Leaf M (capM M q n N) P j) (hD:SpanLen M (capM M q n N) P j d) :
    d=M.one := by
  obtain ⟨a,ha,i,hi,k,hk,p,hp,l,hl,r,hr,b,hb,hA,hI,hK,hP,hL',hR,hB,haQ,hIK,hKN,hBranch,_⟩:=H.2.2.2.2 j hj
  have heB:=field_unique' F HV S H hj 6 (by decide) ⟨hb,hB⟩ hL
  subst b
  rcases hBranch with ⟨_,he,_⟩|⟨hBad,_⟩
  · have hD':=span_len_at F HV S H hj ⟨⟨hi,hI⟩,⟨hk,hK⟩⟩ hD
    rw [he] at hD'
    exact add_cancel_left F HV S _ _ _ hD'
  · exact False.elim ((one_positive F HV S).2 hBad)

theorem span_split_lengths {j l r i k s d dl dr : M.Num} (hj:strict M j N) (hl:strict M l N) (hr:strict M r N)
    (hS:Span M (capM M q n N) P j i k)
    (hSL:Span M (capM M q n N) P l i s)
    (hSR:Span M (capM M q n N) P r s k)
    (hD:SpanLen M (capM M q n N) P j d)
    (hDL:SpanLen M (capM M q n N) P l dl) (hDR:SpanLen M (capM M q n N) P r dr) :
    d=M.add dl dr∧(M.le (M.add i k) (M.add s s)↔M.le dr dl) := by
  have h1:=span_len_at F HV S H hj hS hD
  have h2:=span_len_at F HV S H hl hSL hDL
  have h3:=span_len_at F HV S H hr hSR hDR
  have he:d=M.add dl dr:=by
    apply add_cancel_left F HV S i
    rw [h1,←add_assoc F HV S,h2,h3]
  refine ⟨he,?_⟩
  have hEq:M.add i k=M.add (M.add i i) (M.add dl dr):=by
    rw [←h3,←h2,add_assoc F HV S i,←add_assoc F HV S i]
  have hEq':M.add s s=M.add (M.add i i) (M.add dl dl):=by
    rw [←h2]
    calc
      M.add (M.add i dl) (M.add i dl) = M.add i (M.add dl (M.add i dl)) := add_assoc F HV S _ _ _
      _ = M.add i (M.add i (M.add dl dl)) := by rw [←add_assoc F HV S dl i dl,add_comm F HV S dl i,add_assoc F HV S i dl dl]
      _ = M.add (M.add i i) (M.add dl dl) := (add_assoc F HV S _ _ _).symm
  rw [hEq,hEq']
  constructor
  · intro h
    exact le_cancel_add_left F HV S _ _ _ (le_cancel_add_left F HV S _ _ _ h)
  · intro h
    exact add_le_add_left F HV S _ _ _ (add_le_add_left F HV S _ _ _ h)

theorem larger_span_progress {j v d e : M.Num} (hj:strict M j N) (hv:strict M v N)
    (hV:Larger M (capM M q n N) N P j v)
    (hD:SpanLen M (capM M q n N) P j d) (hE:SpanLen M (capM M q n N) P v e) :
    (v=j∧d=M.one∧e=d)∨
      (strict M j v∧strict M e d∧M.le d (M.add e e)∧Field M (capM M q n N) P v 3 j) := by
  rcases leaf_or_fork F HV S H hj with hLeaf|⟨i,k,l,r,s,hF,hjl,hjr,hNe,hSL,hSR,hLP,hRP⟩
  · have he:=larger_unique F HV S H hj hV (Or.inl ⟨hLeaf,rfl⟩)
    subst v
    exact Or.inl ⟨rfl,leaf_len_one F HV S H hj hLeaf hD,span_len_unique F HV S H hj hE hD⟩
  · have hl:=hF.2.2.2.2.1
    have hr:=hF.2.2.2.2.2.1
    obtain ⟨dl,hdl,_,hDL⟩:=span_len_exists F HV S H hl
    obtain ⟨dr,hdr,_,hDR⟩:=span_len_exists F HV S H hr
    obtain ⟨hSum,hCompare⟩:=span_split_lengths F HV S H hj hl hr hF.2.1 hSL hSR hD hDL hDR
    by_cases hLeft:M.le (M.add i k) (M.add s s)
    · have he:=larger_unique F HV S H hj hV (Or.inr ⟨i,k,l,r,s,hF,Or.inl ⟨hLeft,rfl⟩⟩)
      subst v
      have hLen:=span_len_unique F HV S H hl hE hDL
      subst e
      have hlt:strict M dl d:=by
        rw [hSum]
        have Hlt:=add_strict_left F HV S _ _ dl hdr
        rw [F.B3] at Hlt;exact Hlt
      exact Or.inr ⟨hjl,hlt,by rw [hSum];exact add_le_add_left F HV S _ _ _ (hCompare.mp hLeft),hLP⟩
    · have he:=larger_unique F HV S H hj hV (Or.inr ⟨i,k,l,r,s,hF,Or.inr ⟨hLeft,rfl⟩⟩)
      subst v
      have hLen:=span_len_unique F HV S H hr hE hDR
      subst e
      have hlt:strict M dr d:=by
        rw [hSum,add_comm F HV S dl dr]
        have Hlt:=add_strict_left F HV S _ _ dr hdl
        rw [F.B3] at Hlt;exact Hlt
      have hdrL:M.le dl dr:=(F.B10 _ _).resolve_right (fun h=>hLeft (hCompare.mpr h))
      exact Or.inr ⟨hjr,hlt,by rw [hSum];exact add_le_add_right F HV S _ _ _ hdrL,hRP⟩

#print axioms span_len_at
#print axioms leaf_len_one
#print axioms span_split_lengths
#print axioms larger_span_progress
end
end ATG.PaperIPumpingLarger1075
