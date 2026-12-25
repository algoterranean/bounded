import PaperIISourceSizeEnvelope
import Mathlib.ModelTheory.Complexity
/-! Actual Mathlib first-order structure of the native source hull.
The language has actual tagged words and unary-measured numbers, and
any specified family of standard functions closed on source
representatives. The universal theory transfer is formalized, not
postulated. No identification of this family with all FP is assumed. -/
namespace ATG.PaperII.FirstOrderHull
open PaperI.Native ATG.PaperII ATG.PaperII.Loader
open ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open scoped FirstOrder
noncomputable section
abbrev Bits := PaperI.Native.Bits
abbrev Val := Nat ⊕ Bits

def toFilter (U : Large Bits) : Filter Bits where
  sets := {s | U.mem (fun x=>x∈s)}
  univ_sets := U.whole
  sets_of_superset := fun hs h=>U.mono (fun _ hx=>h hx) hs
  inter_sets := fun hs ht=>U.inter hs ht

instance filter_neBot (U : Large Bits) : (toFilter U).NeBot := by
  constructor
  intro h
  have he : (∅ : Set Bits)∈toFilter U := by rw [h]; exact Filter.mem_bot
  change U.mem (fun x=>False) at he
  exact U.proper he

def ultra (U : Large Bits) : Ultrafilter Bits := Ultrafilter.of (toFilter U)

theorem ultra_exact (U : Large Bits) (p : Bits→Prop) :
    (∀ᶠ x in (ultra U : Filter Bits),p x) ↔ U.mem p := by
  constructor
  · intro hp
    have hwhole : U.mem (fun x=>p x ∨ ¬p x):=U.mono (fun _ _=>Classical.em _) U.whole
    rcases U.split hwhole with h | h
    · exact h
    · exfalso
      have hn0 : (fun x=>¬p x) ∈ (toFilter U).sets := h
      have hn : ∀ᶠ x in (ultra U : Filter Bits),¬p x := Ultrafilter.of_le (toFilter U) hn0
      have hbad := hp.and hn
      have he : (ultra U : Filter Bits)=⊥ := Filter.eventually_false_iff_eq_bot.mp (hbad.mono fun _ hx=>hx.2 hx.1)
      exact (Filter.NeBot.ne (inferInstance : ((ultra U : Filter Bits)).NeBot)) he
  · intro hp
    have hp0 : (fun x=>p x) ∈ (toFilter U).sets := hp
    exact Ultrafilter.of_le (toFilter U) hp0

def RepVal (U : Large Bits) (g : Nat→Routine) (f : Bits→Val) : Prop :=
  (∃ w : Bits→Bits,Represented U g w ∧ EqU U f (fun x=>Sum.inr (w x))) ∨
  (∃ n : Bits→Nat,RepresentedNat U g n ∧ EqU U f (fun x=>Sum.inl (n x)))

theorem repval_raw (U : Large Bits) (g : Nat→Routine) (w : Bits→Bits) (h:Represented U g w) :
    RepVal U g (fun x=>Sum.inr (w x)) := Or.inl ⟨w,h,equ_refl U _⟩

theorem repval_nat (U : Large Bits) (g : Nat→Routine) (n : Bits→Nat) (h:RepresentedNat U g n) :
    RepVal U g (fun x=>Sum.inl (n x)) := Or.inr ⟨n,h,equ_refl U _⟩

theorem repval_saturate (U : Large Bits) (g : Nat→Routine) {f h : Bits→Val}
    (hf:RepVal U g f) (he:EqU U h f) : RepVal U g h := by
  rcases hf with ⟨w,hw,heq⟩|⟨n,hn,heq⟩
  · exact Or.inl ⟨w,hw,equ_trans U he heq⟩
  · exact Or.inr ⟨n,hn,equ_trans U he heq⟩

structure Signature where
  Ops : Nat→Type
  run : ∀ {k},Ops k→(Fin k→Val)→Val

/-- All actual relations may be named. Their explicit native instances
are selected below; this expands the language conservatively for the
purpose of substructure transfer. No relation supplies new witnesses. -/
def Lang (S : Signature) : Language := ⟨S.Ops,fun k=>(Fin k→Val)→Prop⟩

instance stdStructure (S : Signature) : (Lang S).Structure Val where
  funMap := fun f x=>S.run f x
  RelMap := fun r x=>r x

instance : Nonempty Val := ⟨Sum.inl 0⟩

def Ambient (U : Large Bits) := (ultra U : Filter Bits).Product (fun _ : Bits=>Val)
instance ambientStructure (S : Signature) (U : Large Bits) : (Lang S).Structure (Ambient U) :=
  FirstOrder.Language.Ultraproduct.structure

def seq (U : Large Bits) (f : Bits→Val) : Ambient U :=
  (f : (ultra U : Filter Bits).Product (fun _ : Bits=>Val))

instance ambientNonempty (U : Large Bits) : Nonempty (Ambient U) := ⟨seq U (fun _=>Sum.inl 0)⟩

theorem seq_eq (U : Large Bits) (f h : Bits→Val) : seq U f=seq U h ↔ EqU U f h :=
  ⟨fun hh=>(ultra_exact U _).mp (Quotient.exact hh),fun hh=>Quotient.sound ((ultra_exact U _).mpr hh)⟩

def carrier (U : Large Bits) (g : Nat→Routine) (v : Ambient U) : Prop :=
  ∃ f : Bits→Val,seq U f=v ∧ RepVal U g f

theorem carrier_exact (U : Large Bits) (g : Nat→Routine) (f : Bits→Val) :
    carrier U g (seq U f) ↔ RepVal U g f := by
  constructor
  · rintro ⟨h,he,hh⟩
    exact repval_saturate U g hh (equ_symm U ((seq_eq U h f).mp he))
  · intro h
    exact ⟨f,rfl,h⟩

def OpClosed (S : Signature) (U : Large Bits) (g : Nat→Routine) : Prop :=
  ∀ k (f : S.Ops k) (x : Fin k→Bits→Val), (∀ j,RepVal U g (x j)) →
    RepVal U g (fun y=>S.run f (fun j=>x j y))

theorem funMap_seq (S : Signature) (U : Large Bits) {k : Nat} (f : S.Ops k) (x : Fin k→Bits→Val) :
    funMap (L:=Lang S) f (fun j=>seq U (x j))=seq U (fun z=>S.run f (fun j=>x j z)) :=
  FirstOrder.Language.Ultraproduct.funMap_cast (L:=Lang S) f x

/-- Genuine first-order substructure, not just a coordinate syntax. -/
def Hull (S : Signature) (U : Large Bits) (g : Nat→Routine) (cl : OpClosed S U g) :
    (Lang S).Substructure (Ambient U) where
  carrier := {v | carrier U g v}
  fun_mem := by
    intro k f x hx
    classical
    let r:=fun j=>Classical.choose (hx j)
    have hr (j : Fin k):seq U (r j)=x j ∧ RepVal U g (r j):=Classical.choose_spec (hx j)
    have hx':x=(fun j=>seq U (r j)):=funext (fun j=>(hr j).1.symm)
    rw [hx',funMap_seq S U f r]
    exact ⟨_,rfl,cl k f r (fun j=>(hr j).2)⟩

instance hullNonempty (S : Signature) (U : Large Bits) (g : Nat→Routine) (cl : OpClosed S U g) :
    Nonempty (Hull S U g cl) :=
  ⟨⟨seq U (fun x=>Sum.inr (value (g 0) x)),⟨_,rfl,repval_raw U g _ (rep_source U g 0)⟩⟩⟩

def diagonal (S : Signature) (U : Large Bits) : Val ↪ₑ[Lang S] Ambient U where
  toFun := fun v=>seq U (fun _=>v)
  map_formula' {n} φ x := by
    change φ.Realize (fun i=>((fun _ : Bits=>x i) : (ultra U : Filter Bits).Product (fun _ : Bits=>Val))) ↔ φ.Realize x
    rw [FirstOrder.Language.Ultraproduct.realize_formula_cast]
    simp

def UT (S : Signature) : (Lang S).Theory := {φ | φ.IsUniversal ∧ Val ⊨ φ}

instance UT_universal (S : Signature) : (UT S).IsUniversal := ⟨fun _ h=>h.1⟩
instance std_models (S : Signature) : Val ⊨ UT S where
  realize_of_mem := fun _ h=>h.2
instance ambient_models (S : Signature) (U : Large Bits) : Ambient U ⊨ UT S where
  realize_of_mem := fun φ h=>(diagonal S U).map_sentence φ |>.mp h.2

theorem hull_models_UT (S : Signature) (U : Large Bits) (g : Nat→Routine) (cl : OpClosed S U g) :
    Hull S U g cl ⊨ UT S := inferInstance

def ofRep (S : Signature) (U : Large Bits) (g : Nat→Routine) (cl : OpClosed S U g)
    (f : Bits→Val) (h : RepVal U g f) : Hull S U g cl :=
  ⟨seq U f,(carrier_exact U g f).mpr h⟩

theorem rep_exists (S : Signature) (U : Large Bits) (g : Nat→Routine) (cl : OpClosed S U g)
    (a : Hull S U g cl) : ∃ f h,ofRep S U g cl f h=a := by
  obtain ⟨f,he,h⟩:=a.2
  exact ⟨f,h,Subtype.ext he⟩

theorem relation_ofRep (S : Signature) (U : Large Bits) (g : Nat→Routine) (cl : OpClosed S U g)
    {k : Nat} (r : (Fin k→Val)→Prop) (f : Fin k→Bits→Val) (h : ∀ j,RepVal U g (f j)) :
    RelMap (L:=Lang S) r (fun j=>ofRep S U g cl (f j) (h j)) ↔
      U.mem (fun x=>r (fun j=>f j x)) := by
  change RelMap (L:=Lang S) r (fun j=>seq U (f j)) ↔ _
  have hr : RelMap (L:=Lang S) r (fun j=>seq U (f j)) ↔ (∀ᶠ x in (ultra U : Filter Bits),r (fun j=>f j x)) := by
    apply relMap_quotient_mk'
  exact hr.trans (ultra_exact U _)

#print axioms filter_neBot
#print axioms ultra_exact
#print axioms repval_raw
#print axioms repval_nat
#print axioms repval_saturate
#print axioms seq_eq
#print axioms carrier_exact
#print axioms funMap_seq
#print axioms hull_models_UT
#print axioms rep_exists
#print axioms relation_ofRep
end
end ATG.PaperII.FirstOrderHull
