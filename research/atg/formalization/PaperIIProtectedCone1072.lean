import PaperIIStrictCone1072
import PaperIIMultiAnchorPType1072

/-! Rev941 paragraph after thm:multianchor: compressed protected
family is cofinal over OLD negatives if every old negative is
obstructed. It makes no assertion about new keys computed from z. -/
namespace ATG.PaperII.ProtectedCone1072
open Set Filter ConePackedFilter ConePack ConeNative
open StrictCone1072
variable {I : Type} (U : Ultrafilter I) (f : Nat → I → Word)
  (FP : (I → Word) → Prop) (FP' : (NewI I → Word) → Prop)
  (G : (I → Prop) → Prop) (T : (I → Word → Word) → Prop)
  (G' : (NewI I → Prop) → Prop) (T' : (NewI I → Word → Word) → Prop)

def slotGuard (js : List Nat) (p : NewI I) : Prop :=
  ∀ j∈js, slot p.2 j = some (f j p.1)

def finiteToPacked (js : List Nat) (p : NewI I) (w : Word) : Word :=
  match extract (MultiAnchor1072.family f js p.1) w with
  | none => []
  | some (i,v) =>
    match js[i]? with
    | none => []
    | some j => embedWord p.2 j v

theorem finiteToPacked_correct (js : List Nat) (p : NewI I) (w : Word)
    (hs : slotGuard f js p)
    (hv : RawParser.verify (MultiAnchor1072.finiteDisj f js p.1) w = true) :
    RawParser.verify (Dword p.2) (finiteToPacked f js p w) = true := by
  obtain ⟨i,a,v,he,hi,hv'⟩:=extract_correct _ _ hv
  have hmap : js[i]?.map (fun j => f j p.1) = some a := by
    simpa [MultiAnchor1072.family] using hi
  cases hj : js[i]? with
  | none => simp [hj] at hmap
  | some j =>
    have hmem : j ∈ js := List.mem_iff_getElem?.mpr ⟨i,hj⟩
    have ha : f j p.1 = a := by simpa [hj] using hmap
    simp only [finiteToPacked,he,hj]
    exact Dword_embed _ _ _ _ (hs j hmem) (ha.symm ▸ hv')

theorem all_slots (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f)
    (js : List Nat) : {p | slotGuard f js p} ∈ (W : Filter _) := by
  induction js with
  | nil => simp [slotGuard]
  | cons j js ih =>
    apply Filter.mem_of_superset (Filter.inter_mem (cone_slots U f W hW j) ih)
    intro p hp i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hp.1
    · exact hp.2 i hi

theorem finite_red_packed (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f)
    (js : List Nat) (hg : G' (slotGuard f js)) (ht : T' (finiteToPacked f js)) :
    Red W G' T' ((MultiAnchor1072.finiteDisj f js) ∘ Prod.fst) (fun p=>Dword p.2) :=
  ⟨_,_,hg,ht,all_slots U f W hW js,fun p w hp hv=>finiteToPacked_correct f js p w hp hv⟩

def guardSets : Set (Set I) := {s | G (fun x=>x∈s)}

theorem reduced_finite (a : I → Word) (js : List Nat)
    (h : Extension.reduction U (guardSets G) T a (MultiAnchor1072.finiteDisj f js)) :
    Red U G T a (MultiAnchor1072.finiteDisj f js) := by
  obtain ⟨s,hs,t,ht,hv⟩ := h
  exact ⟨fun x=>x∈s,t,hs.1,ht,hs.2,hv⟩

theorem protected_old_cofinal (cl : Specializes f FP FP' G T G' T')
    (hneg : ∀ i, neg U FP (f i))
    (oldObstruction : ∀ a,neg U FP a → MultiAnchor1072.finiteReduction U (guardSets G) T a f)
    (guardLift : ∀ s, G s → G' (s ∘ Prod.fst))
    (transLift : ∀ t, T t → T' (t ∘ Prod.fst))
    (slotFP : ∀ js, G' (slotGuard f js))
    (embedFP : ∀ js, T' (finiteToPacked f js))
    (clred : ReductionClosure G' T') :
    ∃ W : Ultrafilter (NewI I), W.map Prod.fst = U ∧
      neg W FP' (fun p=>Dword p.2) ∧
      (∀ a b : I → Word, Red U G T a b ↔ Red W G' T' (a ∘ Prod.fst) (b ∘ Prod.fst)) ∧
      ∀ a, neg U FP a → neg W FP' (a ∘ Prod.fst) ∧
      Red W G' T' (a ∘ Prod.fst) (fun p=>Dword p.2) := by
  obtain ⟨W,hW,hm⟩:=cone_ultra U f
  refine ⟨W,hm,cone_negative U f FP FP' G T G' T' W hW cl hneg,?_,?_⟩
  · intro a b
    exact ⟨cone_preserves U f G T G' T' W hW guardLift transLift a b,
      fun h => Classical.byContradiction (fun hn =>
        cone_reflects U f FP FP' G T G' T' W hW cl a b hn h)⟩
  · intro a ha
    obtain ⟨js,_,_,hr⟩:=oldObstruction a ha
    have oldR := reduced_finite U f G T a js hr
    have newR := cone_preserves U f G T G' T' W hW guardLift transLift a
      (MultiAnchor1072.finiteDisj f js) oldR
    have toD := finite_red_packed U f G' T' W hW js (slotFP js) (embedFP js)
    exact ⟨cone_old_negative U f FP FP' G T G' T' W hW cl a ha,
      red_trans W G' T' clred _ _ _ newR toD⟩

#print axioms finiteToPacked_correct
#print axioms all_slots
#print axioms finite_red_packed
#print axioms reduced_finite
#print axioms protected_old_cofinal
end ATG.PaperII.ProtectedCone1072
