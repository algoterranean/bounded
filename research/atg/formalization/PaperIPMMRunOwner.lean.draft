import PaperIPMMRunQuotient

/-! The real selected-term independence is tested in one reference full
completion H. If another encoding preserves distinct U-run classes,
its outside-retained edges on any free path have one selected-term tag.
This proof needs no independence assumption on arbitrary full G. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable {N k l s : Nat}

theorem sameRun_unknown_owner (H : Graph N k) (S : Choice N l) (T U : Finset (Edge N k))
    (C : Fin s→Term N k) (hind : WitnessIndependent H S T C)
    (hmem : ∀ e∈U,∃ i,e∈C i) :
    ∀ i j e f,e∈C i→f∈C j→Unknown (G:=H) S T e→Unknown (G:=H) S T f→SameRun H U e f→i=j := by
  have ordered : ∀ d : Nat,∀ i j e f,e∈C i→f∈C j→Unknown (G:=H) S T e→Unknown (G:=H) S T f→
      SameRun H U e f→e.layer.val≤f.layer.val→f.layer.val-e.layer.val=d→i=j := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih=>
      intro i j e f he hf hue huf hr ho hd
      by_cases hknown:BetweenKnown H T e f
      · exact hind i j e f he hf hue huf hr.1 ho hknown
      · unfold BetweenKnown at hknown
        push_neg at hknown
        obtain ⟨a,hea,haf,hnot⟩:=hknown
        let g:=edgeAt H (label H e) a
        have hU:g∈U := hr.2 a (by omega) (by omega)
        obtain ⟨c,hc⟩:=hmem g hU
        have hg:label H g=label H e := edgeAt_label _ _ _
        have hug:Unknown (G:=H) S T g:=⟨hnot,hg.symm ▸ hue.2⟩
        have hgl:g.layer=a:=rfl
        have hr1 : SameRun H U e g := by
          refine ⟨hg.symm,?_⟩
          intro b hb1 hb2
          rw [hgl] at hb1 hb2
          exact hr.2 b (by omega) (by omega)
        have hr2 : SameRun H U g f := by
          refine ⟨hg.trans hr.1,?_⟩
          intro b hb1 hb2
          rw [hgl] at hb1 hb2
          rw [hg]
          exact hr.2 b (by omega) (by omega)
        have h1 := ih (g.layer.val-e.layer.val) (by rw [hgl];omega) i c e g he hc hue hug hr1 (by rw [hgl];omega) rfl
        have h2 := ih (f.layer.val-g.layer.val) (by rw [hgl];omega) c j g f hc hf hug huf hr2 (by rw [hgl];omega) rfl
        exact h1.trans h2
  intro i j e f he hf hue huf hr
  by_cases ho:e.layer.val≤f.layer.val
  · exact ordered _ i j e f he hf hue huf hr ho rfl
  · exact (ordered _ j i f e hf he huf hue (sameRun_symm H U _ _ hr) (by omega) rfl).symm

#print axioms sameRun_unknown_owner
end
end PaperI.PMM
