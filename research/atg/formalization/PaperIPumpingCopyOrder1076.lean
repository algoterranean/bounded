import PaperIPumpingCopyOriginUnique1075

/-! The compacted parse index orders blocks outside, context copies in
increasing copy number, and inside; within a block it strictly preserves
the original active-row order. This is proved on actual supplied count rows
and target addresses, not a presumed sorting map. -/
namespace ATG.PaperIPumpingCopyOrder1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.RelDFA PaperI.DenseRank1075
open ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
noncomputable section
set_option maxHeartbeats 1500000

def Before (M:Model):Slot M→Slot M→Prop
  | .outside r,.outside s=>strict M r s
  | .outside _,.context _ _=>True
  | .outside _,.inside _=>True
  | .context i r,.context j s=>strict M i j∨(i=j∧strict M r s)
  | .context _ _,.inside _=>True
  | .inside r,.inside s=>strict M r s
  | _,_=>False

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem context_address_lt (o c j j' u u':M.Num)
    (hj:strict M j j')(hu:strict M u c):
    strict M (address M o c M.zero (.context j u)) (address M o c M.zero (.context j' u')):=by
  have h0:=add_strict_left A HV ss _ _ (M.add o (M.mul j c)) hu
  have h1:M.le (M.add (M.add o (M.mul j c)) c) (M.add o (M.mul j' c)):=by
    rw [add_assoc A HV ss,←suc_mul A HV ss]
    exact add_le_add_left A HV ss _ _ _ (mul_mono A HV ss _ _ _ (suc_le_of_strict A _ _ hj))
  exact strict_le_trans A HV ss _ _ _ h0 (le_trans A HV ss _ _ _ h1 (A.B8 _ _))

theorem address_order (o c i k:M.Num)(v w:Slot M)
    (hv:legal M o c i k v)(hw:legal M o c i k w)(h:Before M v w):
    strict M (address M o c k v) (address M o c k w):=by
  cases v <;>cases w
  all_goals try contradiction
  · exact h
  · exact strict_le_trans A HV ss _ _ _ hv (middle_bounds A HV ss _ _ _ _ _ hw.1 hw.2).1
  · exact strict_le_trans A HV ss _ _ _ hv (le_trans A HV ss _ _ _ (A.B8 _ _)
      (inside_bounds A HV ss _ _ _ _ _ hw).1)
  · rcases h with hj|⟨he,hu⟩
    · exact context_address_lt A HV ss _ _ _ _ _ _ hj hv.2
    · subst_vars
      exact add_strict_left A HV ss _ _ _ hu
  · exact strict_le_trans A HV ss _ _ _ (middle_bounds A HV ss _ _ _ _ _ hv.1 hv.2).2
      (inside_bounds A HV ss _ _ _ _ _ hw).1
  · exact add_strict_left A HV ss _ _ _ h

theorem rank_before {h:M.Num}(D:Masks M h)(k:M.Num)(v w r s:Slot M)
    (hv:nodeLegal D k v)(hw:nodeLegal D k w)
    (hR:ranked D v r)(hS:ranked D w s)(hB:Before M v w):Before M r s:=by
  cases v <;>cases w <;>cases r <;>cases s <;>
    simp only [ranked] at hR hS
  all_goals try contradiction
  · exact active_rank_lt A HV ss D.out.count hw.1.1 hB hv.2 hR hS
  · trivial
  · trivial
  · obtain ⟨he,hR⟩:=hR
    obtain ⟨hf,hS⟩:=hS
    subst_vars
    rcases hB with hj|⟨he,hlt⟩
    · exact Or.inl hj
    · exact Or.inr ⟨he,active_rank_lt A HV ss D.ctx.count hw.2.1.1 hlt hv.2.2 hR hS⟩
  · trivial
  · exact active_rank_lt A HV ss D.inn.count hw.1.1 hB hv.2 hR hS

theorem target_order {h:M.Num}(D:Masks M h)(k:M.Num)(v w:Slot M)(a b:M.Num)
    (hv:nodeLegal D k v)(hw:nodeLegal D k w)
    (ha:target D k v a)(hb:target D k w b)(hB:Before M v w):strict M a b:=by
  obtain ⟨r,hr,hr',he⟩:=ha
  obtain ⟨s,hs,hs',hf⟩:=hb
  rw [←he,←hf]
  exact address_order A HV ss _ _ _ _ _ _ hr hs (rank_before A HV ss D k v w r s hv hw hr' hs' hB)

#print axioms context_address_lt
#print axioms address_order
#print axioms rank_before
#print axioms target_order
end
end ATG.PaperIPumpingCopyOrder1076
