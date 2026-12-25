import PaperIIAnchorNegativeTrace1073

/-! The logical anchor checker now uses actual raw negative certificate
words and supplied native full-clock traces. These four standard
compiler interfaces are still explicit: guard and transformer
lifting, fixed-term composition, fixed-index certificate production.
In particular this does not claim the variable-index R native
polynomial-time implementation. -/
namespace ATG.PaperII.AnchorNativeInterfaces1073
open Set Filter ConePackedFilter RegionReduction1072
open AnchorCofinalLCC1073 AnchorBadTrace1073 AnchorNegativeTrace1073
open PCMEnum PCMClocked
set_option maxHeartbeats 1500000
abbrev V := RawParser.verify
variable (G : Set (Set Word)) (FP : (Word→Word)→Prop) (T : (Word→Word→Word)→Prop)

structure NativeClosure : Prop where
  guard : ∀ i s,guardPred G s → ∃ q : Routine,∀ x F c,
    decisionValue q (qp x F c)=true ↔ s x ∧ F=H i x
  transform : ∀ t,T t → ∃ q : Routine,∀ x F c w,
    searchValue q (tp x F c w)=t x w
  comp : ∀ r i j l,FP (fun x=>AnchorBadTrace1073.Trans r x (H i x) (baseCert (H l x)) (H j x))
  produce : ∀ r i k,FP (fun x=>makeNeg r x (H i x) (H k x))

theorem captures (U : Ultrafilter Word) (A : Routine) (i : Nat)
    (cl : NativeClosure G FP T)
    (hr : Red U (guardPred G) T (H i) (acon A)) :
    ∃ r k,GloballyAdmissible V (acon A) Q AnchorBadTrace1073.Trans r ∧
      (large U).mem (fun x=>Q r x (H i x) (H k x)=true) := by
  obtain ⟨s,t,hs,ht,hU,hvalid⟩:=hr
  obtain ⟨q,hq⟩:=cl.guard i s hs
  obtain ⟨tr,htr⟩:=cl.transform t ht
  let r:=wordCode (descriptor q tr)
  have hQ : ∀ x F c,Q r x F c=true↔s x ∧ F=H i x := by
    intro x F c
    simpa [Q,r,wordAt_complete,routines_exact] using hq x F c
  have hT : ∀ x F c w,AnchorBadTrace1073.Trans r x F c w=t x w := by
    intro x F c w
    simpa [AnchorBadTrace1073.Trans,r,wordAt_complete,routines_exact] using htr x F c w
  refine ⟨r,0,?_,?_⟩
  · intro x F c w hq' hv
    obtain ⟨hx,hF⟩:=(hQ x F c).mp hq'
    rw [hF] at hv
    rw [hT]
    exact hvalid x w hx hv
  · exact Filter.mem_of_superset hU (fun x hx=>(hQ x _ _).mpr ⟨hx,rfl⟩)

noncomputable def actualChecker (U : Ultrafilter Word) (A : Routine)
    (tails : ∀ n,{x | n<x.length}∈(U : Filter Word))
    (cl : NativeClosure G FP T)
    (enumerates : ∀ w,FP w→∃ j,H j=w) :
    ActualChecker U G FP T H (acon A) where
  R := R A
  Q := Q
  transform := AnchorBadTrace1073.Trans
  index := index
  cert := baseCert
  blacklisted := fun r x=>flag A r x.length=true
  invalidEventually := by
    intro r hn
    obtain ⟨m,hm⟩:=flag_invalid_eventual A r hn
    exact Filter.mem_of_superset (tails m) (fun x hx=>hm x.length (Nat.le_of_lt hx))
  acceptCheck := by
    intro x F c h
    obtain ⟨hq,hf,hs⟩:=R_sound A x F c h
    exact ⟨hq,by simp [hf]⟩
  firstGuard := by
    intro x F c j h hv
    obtain ⟨hq,hf,hs⟩:=R_sound A x F c h
    by_contra hj
    exact Bool.noConfusion (hv.symm.trans (hs j (by omega)))
  fpTransform := cl.comp
  validNeverListed := fun r hr x=>by simp [flag_valid_never A r hr x.length]
  build := by
    intro r i k
    obtain ⟨l,hl⟩:=enumerates _ (cl.produce r i k)
    refine ⟨l,?_⟩
    intro x hq hn hf
    have hn' : flag A r x.length=false := by
      cases hv : flag A r x.length
      · rfl
      · exact False.elim (hn hv)
    rw [hl]
    exact makeNeg_correct A r x (H i x) (H k x) hn' hq
      (fun j hj=>by
        cases ht : V (H i x) (H j x)
        · exact ht
        · exact False.elim (hf j hj ht))
  captures := fun i h=>captures G FP T U A i cl h

theorem concrete_anchor_lcc (U : Ultrafilter Word) (A : Routine)
    (tails : ∀ n,{x | n<x.length}∈(U : Filter Word))
    (cl : NativeClosure G FP T)
    (enumerates : ∀ w,FP w→∃ j,H j=w)
    (genFP : ∀ j,FP (H j))
    (app : ∀ {t h},T t→FP h→FP (fun x=>t x (h x)))
    (aneg : neg U FP (acon A))
    (cofinal : ∀ i,neg U FP (H i)→Red U (guardPred G) T (H i) (acon A)) :
    LCC (large U) H H V (R A) :=
  cofinal_lcc U G FP T H (acon A) app enumerates genFP aneg cofinal
    (actualChecker G FP T U A tails cl enumerates)

#print axioms captures
#print axioms concrete_anchor_lcc
end ATG.PaperII.AnchorNativeInterfaces1073
