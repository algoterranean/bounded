import Std
namespace ATG.G2628
/-- Output zero on every generating column implies zero on all columns.
This is the exact consequence needed, irrespective of how generators
are found or whether their coordinates are efficiently computable. -/
def SpanZero {Rows Cols : Type} (M : Rows→Cols→Nat) (G : List Cols) : Prop :=
    ∀ r, (∀ c∈G,M r c=0) → ∀ c,M r c=0
theorem cover_by_generators {Rows Cols : Type} (M : Rows→Cols→Nat)
    (G : List Cols) (sat : Rows→Prop) (V : Rows→Cols→Prop)
    (span : SpanZero M G)
    (sound : ∀ r c,M r c≠0 → V r c)
    (coverage : ∀ r,sat r→∃ c,M r c≠0) :
    ∀ r,sat r→∃ c∈G,V r c := by
  intro r hs
  obtain ⟨c,hc⟩:=coverage r hs
  by_cases hh : ∃ g∈G,M r g≠0
  · obtain ⟨g,hg,he⟩:=hh
    exact ⟨g,hg,sound r g he⟩
  · have hz : ∀ g∈G,M r g=0 := by
      intro g hg
      by_cases he:M r g=0
      · exact he
      · exact False.elim (hh ⟨g,hg,he⟩)
    exact False.elim (hc (span r hz c))
theorem scaled_diagonal_generators {I : Type} (M : I→I→Nat) (G : List I)
    (span : SpanZero M G) (diag : ∀ i,M i i≠0)
    (off : ∀ i j,i≠j→M i j=0) :
    ∀ i,i∈G := by
  intro i
  by_cases hi:i∈G
  · exact hi
  · have hz : ∀ j∈G,M i j=0 := by
      intro j hj
      apply off
      intro he
      exact hi (he ▸ hj)
    exact False.elim (diag i (span i hz i))
/-- Independent of the adversary history and projection details:
columns carry literal witnesses, sound on all accepted entries;
the advice list need not know which histories were actually reached. -/
theorem history_cover {F H W : Type} (M : (F×H)→W→Nat) (G : List W)
    (sat:F→Prop) (Val:F→W→Prop) (span:SpanZero M G)
    (sound:∀ f h w,M (f,h) w≠0→Val f w)
    (coverage:∀ f,sat f→∃ h w,M (f,h) w≠0) :
    ∀ f,sat f→∃ w∈G,Val f w := by
  intro f hf
  obtain ⟨h,w,hw⟩:=coverage f hf
  exact cover_by_generators M G
    (fun r=>∃ c,M r c≠0) (fun r w=>Val r.1 w) span
    (fun r w=>sound r.1 r.2 w) (fun _ h=>h) (f,h) ⟨w,hw⟩
#print axioms cover_by_generators
#print axioms scaled_diagonal_generators
#print axioms history_cover
end ATG.G2628
