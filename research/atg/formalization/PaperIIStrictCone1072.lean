import PaperIIConePackedFilter

/-! Rev941 cor:strictcone. Actual packed-filter cone compression gives
the strict lower bound when the old negative order has no least
degree. The native compositional closure requirements are explicit;
the no-least hypothesis must not be inferred merely from P != NP. -/
namespace ATG.PaperII.StrictCone1072
open Set Filter ConePackedFilter ConePack
variable {X : Type} (W : Ultrafilter X)
    (Gu : (X → Prop) → Prop) (Tr : (X → Word → Word) → Prop)

structure ReductionClosure : Prop where
  guardInter : ∀ s t, Gu s → Gu t → Gu (fun x=>s x ∧ t x)
  compose : ∀ t u, Tr t → Tr u → Tr (fun x w=>u x (t x w))

theorem red_trans (cl : ReductionClosure Gu Tr) (a b c : X → Word)
    (hab : Red W Gu Tr a b) (hbc : Red W Gu Tr b c) : Red W Gu Tr a c := by
  obtain ⟨s,t,hs,ht,hL,hv⟩ := hab
  obtain ⟨r,u,hr,hu,hK,hU⟩ := hbc
  refine ⟨fun x=>s x∧r x,fun x w=>u x (t x w),cl.guardInter s r hs hr,
    cl.compose t u ht hu,Filter.inter_mem hL hK,?_⟩
  intro x w hx hw
  exact hU x (t x w) hx.2 (hv x w hx.1 hw)

variable {I : Type} (U : Ultrafilter I) (f : Nat → I → Word)
  (FP : (I → Word) → Prop) (FP' : (NewI I → Word) → Prop)
  (G : (I → Prop) → Prop) (T : (I → Word → Word) → Prop)
  (G' : (NewI I → Prop) → Prop) (T' : (NewI I → Word → Word) → Prop)

def noLeast : Prop := ∀ a : I → Word, neg U FP a →
  ∃ b : I → Word, neg U FP b ∧ ¬ Red U G T b a

/-- In the actual extension, every old negative survives and reduces
to the one packed negative. No old negative reduces in the other
direction. Entire old order is reflected. -/
theorem strict_common_negative (cl : Specializes f FP FP' G T G' T')
    (hneg : ∀ i, neg U FP (f i))
    (hcovers : ∀ a, neg U FP a → ∃ i, f i = a)
    (hleast : noLeast U FP G T)
    (guardLift : ∀ s, G s → G' (s ∘ Prod.fst))
    (transLift : ∀ t, T t → T' (t ∘ Prod.fst))
    (termLift : ∀ t, FP t → FP' (t ∘ Prod.fst))
    (slotFP : ∀ i, G' (fun p => slot p.2 i = some (f i p.1)))
    (embedFP : ∀ i, T' (fun p w => embedWord p.2 i w))
    (clred : ReductionClosure G' T') :
    ∃ W : Ultrafilter (NewI I),
      W.map Prod.fst = U ∧ neg W FP' (fun p => Dword p.2) ∧
      (∀ a b : I → Word, Red U G T a b ↔ Red W G' T' (a ∘ Prod.fst) (b ∘ Prod.fst)) ∧
      (∀ a : I → Word, neg U FP a →
        neg W FP' (a ∘ Prod.fst) ∧
        Red W G' T' (a ∘ Prod.fst) (fun p => Dword p.2) ∧
        ¬ Red W G' T' (fun p => Dword p.2) (a ∘ Prod.fst)) := by
  obtain ⟨W,hproj,hvalid,hslots,hD,hN,hP,hR,hI,hA⟩ :=
    full_cone_compression U f FP FP' G T G' T' cl hneg guardLift transLift termLift slotFP embedFP
  refine ⟨W,hproj,hD,hR,?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := hcovers a ha
  refine ⟨hN a ha,hi ▸ hI i,?_⟩
  intro hr
  obtain ⟨b,hb,hba⟩ := hleast a ha
  obtain ⟨j,hj⟩ := hcovers b hb
  have hbD : Red W G' T' (b ∘ Prod.fst) (fun p=>Dword p.2) := hj ▸ hI j
  exact hba ((hR b a).mpr
    (red_trans W G' T' clred _ _ _ hbD hr))

/-- A strict old descending sequence is strictly above the new
negative anchor even when the old entire order has a different least
degree. This uses only preserved nonreductions and adjacent strictness. -/
theorem strict_below_chain (cl : Specializes f FP FP' G T G' T')
    (hneg : ∀ i, neg U FP (f i))
    (strict : ∀ i, ¬ Red U G T (f (i+1)) (f i))
    (guardLift : ∀ s, G s → G' (s ∘ Prod.fst))
    (transLift : ∀ t, T t → T' (t ∘ Prod.fst))
    (termLift : ∀ t, FP t → FP' (t ∘ Prod.fst))
    (slotFP : ∀ i, G' (fun p => slot p.2 i = some (f i p.1)))
    (embedFP : ∀ i, T' (fun p w => embedWord p.2 i w))
    (clred : ReductionClosure G' T') :
    ∃ W : Ultrafilter (NewI I),
      W.map Prod.fst = U ∧ neg W FP' (fun p => Dword p.2) ∧
      (∀ a b : I → Word, Red U G T a b ↔ Red W G' T' (a ∘ Prod.fst) (b ∘ Prod.fst)) ∧
      ∀ i, Red W G' T' (f i ∘ Prod.fst) (fun p => Dword p.2) ∧
           ¬ Red W G' T' (fun p=>Dword p.2) (f i ∘ Prod.fst) := by
  obtain ⟨W,hproj,hvalid,hslots,hD,hN,hP,hR,hI,hA⟩ :=
    full_cone_compression U f FP FP' G T G' T' cl hneg guardLift transLift termLift slotFP embedFP
  refine ⟨W,hproj,hD,hR,fun i => ⟨hI i,?_⟩⟩
  intro hr
  exact strict i ((hR (f (i+1)) (f i)).mpr
    (red_trans W G' T' clred _ _ _ (hI (i+1)) hr))

#print axioms red_trans
#print axioms strict_common_negative
#print axioms strict_below_chain
end ATG.PaperII.StrictCone1072
