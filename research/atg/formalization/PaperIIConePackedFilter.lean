import PaperIIConePack
import Mathlib.ModelTheory.Satisfiability

/-! Full-projection model for Paper II cone compression. Build an actual
filter by eventual U-largeness along every sufficiently long fixed
packing. Each fixed packing is allowed its own FP exponent. This
proves old nonreduction reflection by specializing the *entire* new
guard/transformer, not by silently assuming global negative soundness.
-/
namespace ATG.PaperII.ConePackedFilter
open Set Filter
open ConeNative ConePack
abbrev V := RawParser.verify
abbrev NewI (I : Type) := I × Word
variable {I : Type} (U : Ultrafilter I) (f : Nat → I → Word)

/-- Genuine fixed finite packing, not an effectively uniform family
of clock exponents. -/
def entries (n : Nat) (x : I) : List Word := (List.range n).map (fun i => f i x)
def pack (n : Nat) (x : I) : Word := encode (entries f n x)
def sectionAt (n : Nat) (x : I) : NewI I := (x, pack f n x)

theorem slot_exact {n i : Nat} (h : i < n) (x : I) :
    slot (pack f n x) i = some (f i x) := by
  simp [slot,pack,entries,decode_complete,h]

def coneFilter : Filter (NewI I) where
  sets := {E | ∃ n, ∀ k, n ≤ k → sectionAt f k ⁻¹' E ∈ (U : Filter I)}
  univ_sets := ⟨0,fun _ _ => Filter.univ_mem⟩
  sets_of_superset := by
    rintro E H ⟨n,hn⟩ h
    exact ⟨n,fun k hk => Filter.mem_of_superset (hn k hk) (fun _ hx => h hx)⟩
  inter_sets := by
    rintro E H ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨max n m,fun k hk => Filter.inter_mem
      (hn k (by omega)) (hm k (by omega))⟩

theorem cone_neBot : (coneFilter U f).NeBot := by
  constructor
  intro h
  have he : (∅ : Set (NewI I)) ∈ coneFilter U f := by rw [h]; exact Filter.mem_bot
  obtain ⟨n,hn⟩ := he
  have hn' := hn n (le_refl n)
  exact Filter.empty_notMem _ hn'

theorem cone_ultra :
    ∃ W : Ultrafilter (NewI I), (W : Filter (NewI I)) ≤ coneFilter U f ∧
      W.map Prod.fst = U := by
  obtain ⟨W,hW⟩ := Filter.exists_ultrafilter_iff.mpr (cone_neBot U f)
  refine ⟨W,hW,?_⟩
  apply Ultrafilter.eq_of_le
  intro E hE
  apply hW
  exact ⟨0,fun _ _ => hE⟩

theorem cone_slots (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f)
    (i : Nat) :
    {p : NewI I | slot p.2 i = some (f i p.1)} ∈ (W : Filter _) := by
  apply hW
  refine ⟨i+1,fun k hk => ?_⟩
  apply Filter.mem_of_superset Filter.univ_mem
  intro x _
  exact slot_exact f (by omega) x

/-- Real nonprincipality transfers if the old parameter length is
unbounded in U. -/
theorem cone_unbounded (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f)
    (len : I → Nat) (hu : ∀ c, {x | c < len x} ∈ (U : Filter I)) :
    ∀ c, {p : NewI I | c < len p.1} ∈ (W : Filter _) :=
  fun c => hW ⟨0,fun _ _ => hu c⟩

def neg {X : Type} (W : Ultrafilter X) (FP : (X → Word) → Prop)
    (a : X → Word) : Prop :=
  ∀ t, FP t → {x | V (a x) (t x) = false} ∈ (W : Filter X)

def Red {X : Type} (W : Ultrafilter X) (Gu : (X → Prop) → Prop)
    (Tr : (X → Word → Word) → Prop) (a b : X → Word) : Prop :=
  ∃ s t, Gu s ∧ Tr t ∧ {x | s x} ∈ (W : Filter X) ∧
    ∀ x w, s x → V (a x) w = true → V (b x) (t x w) = true

variable (FP : (I → Word) → Prop)
  (FP' : (NewI I → Word) → Prop)
  (Gu : (I → Prop) → Prop) (Tr : (I → Word → Word) → Prop)
  (Gu' : (NewI I → Prop) → Prop) (Tr' : (NewI I → Word → Word) → Prop)

/-- Actual fixed-packing specialization closure; mathematical
statements below identify exactly where FP closure is used. -/
structure Specializes : Prop where
  term : ∀ n t, FP' t → FP (t ∘ sectionAt f n)
  guard : ∀ n s, Gu' s → Gu (s ∘ sectionAt f n)
  trans : ∀ n t, Tr' t → Tr (t ∘ sectionAt f n)
  extractTerm : ∀ n t, FP' t →
    FP (fun x => ((extractWord (pack f n x) (t (sectionAt f n x))).map Prod.snd).getD [])

theorem finite_bad_all (W : Ultrafilter I) (A : Nat → Set I)
    (n : Nat) (h : ∀ i, i < n → A i ∈ (W : Filter I)) :
    {x | ∀ i, i < n → x ∈ A i} ∈ (W : Filter I) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun i hi => h i (by omega))
    apply Filter.mem_of_superset (Filter.inter_mem hprev (h n (by omega)))
    intro x hx i hi
    by_cases he : i = n
    · simpa [he] using hx.2
    · exact hx.1 i (by omega)

theorem cone_negative (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f)
    (cl : Specializes f FP FP' Gu Tr Gu' Tr')
    (hn : ∀ i, neg U FP (f i)) :
    neg W FP' (fun p => Dword p.2) := by
  intro t ht
  apply hW
  refine ⟨0,fun n _ => ?_⟩
  let p := fun x => ((extractWord (pack f n x) (t (sectionAt f n x))).map Prod.snd).getD []
  have hp : FP p := cl.extractTerm n t ht
  have hall := finite_bad_all U (fun i => {x | V (f i x) (p x) = false}) n
    (fun i _ => hn i p hp)
  apply Filter.mem_of_superset hall
  intro x hx
  change V (Dword (pack f n x)) (t (sectionAt f n x)) = false
  cases h : V (Dword (pack f n x)) (t (sectionAt f n x))
  · rfl
  · obtain ⟨i,g,b,he,hslot,hv⟩ := Dword_extract _ _ h
    have hi : i < n := by
      have hslot' : (entries f n x)[i]? = some g := by
        simpa [slot,pack,decode_complete] using hslot
      have hi' := List.getElem?_eq_some_iff.mp hslot'
      simpa [entries] using hi'.1
    rw [slot_exact f hi x] at hslot
    have hg : g = f i x := (Option.some.inj hslot).symm
    subst g
    have hpb : p x = b := by simp [p,he]
    have hf := hx i hi
    change V (f i x) (p x) = false at hf
    rw [hpb] at hf
    change RawParser.verify (f i x) b = false at hf
    rw [hv] at hf
    contradiction

theorem cone_old_negative (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f)
    (cl : Specializes f FP FP' Gu Tr Gu' Tr') (a : I → Word) (ha : neg U FP a) :
    neg W FP' (a ∘ Prod.fst) := by
  intro t ht
  apply hW
  exact ⟨0,fun n _ => ha _ (cl.term n t ht)⟩

theorem cone_reflects (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f)
    (cl : Specializes f FP FP' Gu Tr Gu' Tr') (a b : I → Word)
    (hn : ¬ Red U Gu Tr a b) :
    ¬ Red W Gu' Tr' (a ∘ Prod.fst) (b ∘ Prod.fst) := by
  rintro ⟨s,t,hs,ht,hlarge,hvalid⟩
  have hfail : ∀ n, {x | ¬ s (sectionAt f n x)} ∈ (U : Filter I) := by
    intro n
    apply Ultrafilter.compl_mem_iff_notMem.mpr
    intro hn'
    apply hn
    refine ⟨s ∘ sectionAt f n,t ∘ sectionAt f n,cl.guard n s hs,
      cl.trans n t ht,hn',?_⟩
    exact fun x w hS hv => hvalid (sectionAt f n x) w hS hv
  have hneg : {p : NewI I | ¬ s p} ∈ (W : Filter _) :=
    hW ⟨0,fun n _ => hfail n⟩
  obtain ⟨p,hp⟩ := Filter.nonempty_of_mem (Filter.inter_mem hlarge hneg)
  exact hp.2 hp.1

theorem cone_preserves (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f)
    (guardLift : ∀ s, Gu s → Gu' (s ∘ Prod.fst))
    (transLift : ∀ t, Tr t → Tr' (t ∘ Prod.fst))
    (a b : I → Word) (hr : Red U Gu Tr a b) :
    Red W Gu' Tr' (a ∘ Prod.fst) (b ∘ Prod.fst) := by
  obtain ⟨s,t,hs,ht,hlarge,hvalid⟩ := hr
  exact ⟨s ∘ Prod.fst,t ∘ Prod.fst,guardLift s hs,transLift t ht,
    hW ⟨0,fun _ _ => hlarge⟩,fun p w hp hw => hvalid p.1 w hp hw⟩

theorem cone_injects (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f)
    (i : Nat)
    (slotFP : Gu' (fun p => slot p.2 i = some (f i p.1)))
    (embedFP : Tr' (fun p w => embedWord p.2 i w)) :
    Red W Gu' Tr' (f i ∘ Prod.fst) (fun p => Dword p.2) :=
  ⟨_,_,slotFP,embedFP,cone_slots U f W hW i,
    fun _ _ hp hw => Dword_embed _ _ _ _ hp hw⟩

theorem cone_ambient_positive (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f)
    (i : Nat) (hp : {x : I | ∃ w, V (f i x) w = true} ∈ (U : Filter I)) :
    {p : NewI I | ∃ w, V (Dword p.2) w = true} ∈ (W : Filter _) := by
  have hs := cone_slots U f W hW i
  have hl : {p : NewI I | ∃ w, V (f i p.1) w = true} ∈ (W : Filter _) :=
    hW ⟨0,fun _ _ => hp⟩
  apply Filter.mem_of_superset (Filter.inter_mem hs hl)
  intro p h
  obtain ⟨w,hw⟩ := h.2
  exact ⟨embedWord p.2 i w,Dword_embed _ _ _ _ h.1 hw⟩

theorem cone_valid (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f) :
    {p : NewI I | ∃ ws : List Word, decode p.2 = some ws ∧ ws ≠ []} ∈ (W : Filter _) := by
  apply hW
  refine ⟨1,fun n hn => ?_⟩
  apply Filter.mem_of_superset Filter.univ_mem
  intro x _
  refine ⟨entries f n x,decode_complete _,?_⟩
  intro he
  have hl := congrArg List.length he
  simp [entries] at hl
  omega

theorem cone_old_positive (W : Ultrafilter (NewI I)) (hW : (W : Filter _) ≤ coneFilter U f)
    (termLift : ∀ t, FP t → FP' (t ∘ Prod.fst)) (a : I → Word)
    (ha : ∃ t, FP t ∧ {x | V (a x) (t x) = true} ∈ (U : Filter I)) :
    ∃ t, FP' t ∧ {p : NewI I | V (a p.1) (t p) = true} ∈ (W : Filter _) := by
  obtain ⟨t,ht,hv⟩ := ha
  exact ⟨t ∘ Prod.fst,termLift t ht,hW ⟨0,fun _ _ => hv⟩⟩

/-- Full cone compression with actual packed single-word parameter and
marked CNF selector, exact old projection and order reflection. The FP
closure interface is explicit, no common exponent or effective enumeration
of the family is assumed. The conclusion applies to every old raw key,
not only the compressed family. -/
theorem full_cone_compression
    (cl : Specializes f FP FP' Gu Tr Gu' Tr')
    (hn : ∀ i, neg U FP (f i))
    (guardLift : ∀ s, Gu s → Gu' (s ∘ Prod.fst))
    (transLift : ∀ t, Tr t → Tr' (t ∘ Prod.fst))
    (termLift : ∀ t, FP t → FP' (t ∘ Prod.fst))
    (slotFP : ∀ i, Gu' (fun p => slot p.2 i = some (f i p.1)))
    (embedFP : ∀ i, Tr' (fun p w => embedWord p.2 i w)) :
    ∃ W : Ultrafilter (NewI I),
      W.map Prod.fst = U ∧
      {p : NewI I | ∃ ws : List Word, decode p.2 = some ws ∧ ws ≠ []} ∈ (W : Filter _) ∧
      (∀ i, {p : NewI I | slot p.2 i = some (f i p.1)} ∈ (W : Filter _)) ∧
      neg W FP' (fun p => Dword p.2) ∧
      (∀ a : I → Word, neg U FP a → neg W FP' (a ∘ Prod.fst)) ∧
      (∀ a : I → Word, (∃ t, FP t ∧ {x | V (a x) (t x) = true} ∈ (U : Filter I)) →
        ∃ t, FP' t ∧ {p : NewI I | V (a p.1) (t p) = true} ∈ (W : Filter _)) ∧
      (∀ a b : I → Word, Red U Gu Tr a b ↔
        Red W Gu' Tr' (a ∘ Prod.fst) (b ∘ Prod.fst)) ∧
      (∀ i, Red W Gu' Tr' (f i ∘ Prod.fst) (fun p => Dword p.2)) ∧
      (∀ i, {x : I | ∃ w, V (f i x) w = true} ∈ (U : Filter I) →
        {p : NewI I | ∃ w, V (Dword p.2) w = true} ∈ (W : Filter _)) := by
  obtain ⟨W,hW,hmap⟩ := cone_ultra U f
  refine ⟨W,hmap,cone_valid U f W hW,cone_slots U f W hW,
    cone_negative U f FP FP' Gu Tr Gu' Tr' W hW cl hn,
    cone_old_negative U f FP FP' Gu Tr Gu' Tr' W hW cl,
    cone_old_positive U f FP FP' W hW termLift,?_,
    fun i => cone_injects U f Gu' Tr' W hW i (slotFP i) (embedFP i),
    cone_ambient_positive U f W hW⟩
  intro a b
  constructor
  · exact cone_preserves U f Gu Tr Gu' Tr' W hW guardLift transLift a b
  · intro h
    by_contra hn'
    exact cone_reflects U f FP FP' Gu Tr Gu' Tr' W hW cl a b hn' h

#print axioms slot_exact
#print axioms cone_neBot
#print axioms cone_ultra
#print axioms cone_slots
#print axioms cone_unbounded
#print axioms finite_bad_all
#print axioms cone_negative
#print axioms cone_old_negative
#print axioms cone_reflects
#print axioms cone_preserves
#print axioms cone_injects
#print axioms cone_ambient_positive
#print axioms cone_valid
#print axioms cone_old_positive
#print axioms full_cone_compression
end ATG.PaperII.ConePackedFilter
