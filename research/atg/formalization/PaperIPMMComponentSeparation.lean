import PaperIPMMDecodeIteration

/-! The path-encoding hypothesis (distinct partial components remain on
distinct full paths) converts actual BIP independence of selected unknown
edges into the precise decoder separation property. Along one encoded
partial component, adjacent unknown labels cannot differ if all edges
between them are retained. Inductively no unknown labels differ at all. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {N k l s : Nat}

def Unknown {G : Graph N k} (S : Choice N l) (T : Finset (Edge N k)) (e : Edge N k) : Prop :=
  e∉T ∧ label G e∈S.val

def BetweenKnown (G : Graph N k) (T : Finset (Edge N k)) (e f : Edge N k) : Prop :=
  ∀ j : Fin k,e.layer.val<j.val→j.val<f.layer.val→edgeAt G (label G e) j∈T

/-- Exact ordered-pair BIP independence on a genuine graph: equal or
connected unknown edges of distinct terms are forbidden. The empty
interval includes the shared-edge and adjacent-edge cases. -/
def WitnessIndependent (G : Graph N k) (S : Choice N l) (T : Finset (Edge N k)) (C : Fin s→Term N k) : Prop :=
  ∀ i j e f,e∈C i→f∈C j→Unknown (G:=G) S T e→Unknown (G:=G) S T f→
    label G e=label G f→e.layer.val≤f.layer.val→BetweenKnown G T e f→i=j

/-- A genuine encoded graph keeps distinct partial connected components
of U (the union of selected free edges) on distinct complete paths.
Equivalently, whenever two U edges share a full path, every intermediate
edge on it is also in U. This is the exact separation event counted in
previous cycle, once the actual U components have been extracted. -/
def NoMergedComponents (G : Graph N k) (S : Choice N l) (C : Fin s→Term N k) : Prop :=
  ∀ i j e f,e∈C i→f∈C j→label G e∈S.val→label G e=label G f→
    ∀ a : Fin k,e.layer.val<a.val→a.val<f.layer.val→∃ h,edgeAt G (label G e) a∈C h

theorem separation_from_independence (G : Graph N k) (S : Choice N l) (T : Finset (Edge N k))
    (C : Fin s→Term N k) (hi:WitnessIndependent G S T C) (hn:NoMergedComponents G S C) :
    ∀ (i j : Fin s) (e f : Edge N k),e∈C i→f∈C j→e∉T→f∉T→label G e∈S.val→label G e=label G f→i=j := by
  have ordered : ∀ d : Nat,∀ (i j : Fin s) (e f : Edge N k),
      e∈C i→f∈C j→Unknown (G:=G) S T e→Unknown (G:=G) S T f→label G e=label G f→
      e.layer.val≤f.layer.val→f.layer.val-e.layer.val=d→i=j := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih=>
      intro i j e f he hf hue huf hl ho hd
      by_cases hh:BetweenKnown G T e f
      · exact hi i j e f he hf hue huf hl ho hh
      · unfold BetweenKnown at hh
        push_neg at hh
        obtain ⟨a,ha,haf,hnot⟩:=hh
        obtain ⟨c,hc⟩:=hn i j e f he hf hue.2 hl a ha haf
        let g:=edgeAt G (label G e) a
        have hg:label G g=label G e := edgeAt_label _ _ _
        have hug:Unknown (G:=G) S T g:=⟨hnot,hg.symm ▸ hue.2⟩
        have hgl:g.layer=a:=rfl
        have hd1 : g.layer.val-e.layer.val<d := by rw [hgl];omega
        have hd2 : f.layer.val-g.layer.val<d := by rw [hgl];omega
        have h1 := ih _ hd1 i c e g he hc hue hug hg.symm (by rw [hgl];omega) rfl
        have h2 := ih _ hd2 c j g f hc hf hug huf (hg.trans hl) (by rw [hgl];omega) rfl
        exact h1.trans h2
  intro i j e f he hf hne hnf hfree hl
  have hue : Unknown (G:=G) S T e:=⟨hne,hfree⟩
  have huf : Unknown (G:=G) S T f:=⟨hnf,hl ▸ hfree⟩
  by_cases ho:e.layer.val≤f.layer.val
  · exact ordered _ i j e f he hf hue huf hl ho rfl
  · exact (ordered _ j i f e hf he huf hue hl.symm (by omega) rfl).symm

#print axioms separation_from_independence
end
end PaperI.PMM
