import PaperIIHardCommonDescent1073

/-! Rev941 Theorem 7.1's cofinality-to-LCC implication at the actual
certificate checker interface. This discharges the missing logical
assembly from the old blacklist compatibility and coverage lemmas.
The native compiler, genuine global-admissibility enumeration and
fixed-index certificate production conditions remain explicit. -/
namespace ATG.PaperII.AnchorCofinalLCC1073
open Set Filter ConePackedFilter RegionReduction1072
abbrev V := RawParser.verify
variable {I : Type} (U : Ultrafilter I) (G : Set (Set I))
    (FP : (I→Word)→Prop) (T : (I→Word→Word)→Prop) (gen : Nat→I→Word)
    (a : I→Word)

def large : Large I where
  mem p:={x | p x}∈(U : Filter I)
  whole:=Filter.univ_mem
  proper:=Filter.empty_notMem _
  mono h hp:=Filter.mem_of_superset hp h
  inter h k:=Filter.inter_mem h k
  split:=by intro p q h; exact Ultrafilter.union_mem_iff.mp h

def iface (app : ∀ {t h},T t→FP h→FP (fun x=>t x (h x))) : FPInterface I Word :=
  ⟨FP,T,guardPred G,app⟩

theorem neg_iff_noWitness (app : ∀ {t h},T t→FP h→FP (fun x=>t x (h x))) :
    neg U FP a ↔ ¬HasWitness (large U) (iface G FP T app) V a := by
  constructor
  · intro hn
    rintro ⟨t,ht,hv⟩
    obtain ⟨x,hx⟩:=Filter.nonempty_of_mem (Filter.inter_mem hv (hn t ht))
    exact Bool.noConfusion (hx.1.symm.trans hx.2)
  · intro hn t ht
    have hno : {x | V (a x) (t x)=true}∉(U : Filter I) :=
      fun h=>hn ⟨t,ht,h⟩
    apply Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hno)
    intro x hx
    change V (a x) (t x)=false
    cases h : V (a x) (t x)
    · rfl
    · exact False.elim (hx h)

structure ActualChecker where
  R : I→Word→Word→Bool
  Q : Nat→I→Word→Word→Bool
  transform : Nat→I→Word→Word→Word→Word
  index : Word→Nat
  cert : Word→Word
  blacklisted : Nat→I→Prop
  invalidEventually : ∀ r,¬GloballyAdmissible V a Q transform r →
    (large U).mem (blacklisted r)
  acceptCheck : ∀ x f c,R x f c=true →
    Q (index c) x f (cert c)=true ∧ ¬blacklisted (index c) x
  firstGuard : ∀ x f c j,R x f c=true → V f (gen j x)=true → index c<j
  fpTransform : ∀ r i j l,
    FP (fun x=>transform r x (gen i x) (cert (gen l x)) (gen j x))
  validNeverListed : ∀ r,GloballyAdmissible V a Q transform r → ∀ x,¬blacklisted r x
  build : ∀ r i k,∃ l,∀ x,Q r x (gen i x) (gen k x)=true →
    ¬blacklisted r x → (∀ j≤r,V (gen i x) (gen j x)≠true) → R x (gen i x) (gen l x)=true
  captures : ∀ i,Red U (guardPred G) T (gen i) a →
     ∃ r k,GloballyAdmissible V a Q transform r ∧
      (large U).mem (fun x=>Q r x (gen i x) (gen k x)=true)

theorem cofinal_lcc (app : ∀ {t h},T t→FP h→FP (fun x=>t x (h x)))
    (enumerates : ∀ w,FP w→∃ j,gen j=w)
    (genFP : ∀ j,FP (gen j))
    (aneg : neg U FP a)
    (cofinal : ∀ i,neg U FP (gen i)→Red U (guardPred G) T (gen i) a)
    (C : ActualChecker U G FP T gen a) :
    LCC (large U) gen gen V C.R := by
  let P := iface G FP T app
  have hn : ¬HasWitness (large U) P V a :=
    (neg_iff_noWitness U G FP T a app).mp aneg
  have hcomp := blacklist_compatibility (large U) P V a gen gen C.R C.Q C.transform
    C.index C.cert C.blacklisted hn C.invalidEventually C.acceptCheck C.firstGuard C.fpTransform
  have hcov := anchor_certificate_coverage (large U) P V a gen gen C.R C.Q C.transform
    C.blacklisted enumerates (fun i hi=>C.captures i
      (cofinal i ((neg_iff_noWitness U G FP T (gen i) app).mpr hi)))
    genFP C.validNeverListed C.build
  refine ⟨hcomp,?_⟩
  intro i
  obtain ⟨b,hb⟩:=hcov i
  exact ⟨b,b,hb.elim (fun h=>(large U).mono (fun _ h=>Or.inl h) h)
    (fun h=>(large U).mono (fun _ h=>Or.inr h) h)⟩

/-- Exact obstruction needed for common descent follows from absence
of LCC for the specified represented generators, provided every
negative FP anchor has the explicit actual checker interface.
A further model theorem is needed to infer this absence from
nonexistence of a terminal-total model in an arbitrary hull. -/
theorem noLeast_of_noLCC (F : Filter I)
    (app : ∀ {t h},T t→FP h→FP (fun x=>t x (h x)))
    (enumerates : ∀ w,FP w→∃ j,gen j=w)
    (genFP : ∀ j,FP (gen j))
    (checker : ∀ U : Ultrafilter I,(U : Filter I)≤F → ∀ a,FP a→neg U FP a→
       Nonempty (ActualChecker U G FP T gen a))
    (noLCC : ∀ U : Ultrafilter I,(U : Filter I)≤F → ∀ R,
      ¬LCC (large U) gen gen V R) :
    CommonDescent1073.noLeast F G FP T gen := by
  intro U hU a ha hn
  by_contra h
  have hcofinal : ∀ i,neg U FP (gen i)→Red U (guardPred G) T (gen i) a := by
    intro i hi
    by_contra hr
    exact h ⟨i,hi,hr⟩
  obtain ⟨C⟩:=checker U hU a ha hn
  exact noLCC U hU C.R (cofinal_lcc U G FP T gen a app enumerates genFP hn hcofinal C)

#print axioms neg_iff_noWitness
#print axioms cofinal_lcc
#print axioms noLeast_of_noLCC
end ATG.PaperII.AnchorCofinalLCC1073
