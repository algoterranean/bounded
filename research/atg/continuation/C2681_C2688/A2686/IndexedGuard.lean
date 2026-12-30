import PaperIIPCMClocked
namespace ATG.PaperII.IndexedGuard2686
open PCMClocked PCMEnum PCMNativeCert PaperI.Native

structure PairReceipt where
  hCert : Cert
  w : Word
  dCert : Cert
  out : Word

def pairCheck (h d : Routine) (x : Word) (decoderInput : Word→Word)
    (good : Word→Bool) (r : PairReceipt) : Bool :=
    (searchCert h x r.hCert == some r.w) &&
    (searchCert d (decoderInput r.w) r.dCert == some r.out) && !good r.out

theorem pair_sound (h d : Routine) (x : Word) (D : Word→Word) (good : Word→Bool)
    (r : PairReceipt) (hr : pairCheck h d x D good r=true) :
    good (searchValue d (D (searchValue h x)))=false := by
  simp only [pairCheck,Bool.and_eq_true,beq_iff_eq] at hr
  have hh := searchCert_sound hr.1.1
  have hd := searchCert_sound hr.1.2
  rw [hh,hd]
  simpa using hr.2

def menuCheck (h d : Routine) (D : Word→Word) (good : Word→Bool) :
    List Word → List PairReceipt → Bool
  | [],[] => true
  | x::xs,r::rs => pairCheck h d x D good r && menuCheck h d D good xs rs
  | _,_ => false

theorem menu_length (h d : Routine) (D : Word→Word) (good : Word→Bool)
    (xs : List Word) (rs : List PairReceipt) (hR : menuCheck h d D good xs rs=true) :
    xs.length=rs.length := by
  induction xs generalizing rs with
  | nil=>cases rs <;> simp [menuCheck] at hR ⊢
  | cons x xs ih=>
    cases rs with
    | nil=>simp [menuCheck] at hR
    | cons r rs=>
      simp only [menuCheck,Bool.and_eq_true] at hR
      simp [ih rs hR.2]

theorem menu_sound (h d : Routine) (D : Word→Word) (good : Word→Bool)
    (xs : List Word) (rs : List PairReceipt) (hR : menuCheck h d D good xs rs=true) :
    ∀ x∈xs,good (searchValue d (D (searchValue h x)))=false := by
  induction xs generalizing rs with
  | nil=>simp
  | cons y ys ih=>
    cases rs with
    | nil=>simp [menuCheck] at hR
    | cons r rs=>
      simp only [menuCheck,Bool.and_eq_true] at hR
      intro x hx
      rcases List.mem_cons.mp hx with he|hm
      · subst x;exact pair_sound h d y D good r hR.1
      · exact ih rs hR.2 x hm

def guardCheck (i : Nat) (d : Routine) (D : Word→Word) (good : Word→Bool)
    (inputs : Nat→List Word) (paid : List (List PairReceipt)) : Bool :=
    (paid.length == i+1) && (List.range paid.length).all (fun j=>
      menuCheck (routineAt j) d D good (inputs j) (paid[j]?.getD []))

theorem guard_paid_covers (i : Nat) (d : Routine) (D : Word→Word) (good : Word→Bool)
    (inputs : Nat→List Word) (paid : List (List PairReceipt))
    (h : guardCheck i d D good inputs paid=true) (j : Nat) (hj:j≤i) :
    ∀ x∈inputs j, good (searchValue d (D (searchValue (routineAt j) x)))=false := by
  simp only [guardCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  have hm : j∈List.range paid.length := List.mem_range.mpr (by omega)
  exact menu_sound _ _ _ _ _ _ (h.2 j hm)

/-- A paired enumeration of program and numerical-advice descriptors may
repeat a program with arbitrary different finite domains. The same exact
paid prefix guard works for any fixed effective recipe enumeration. -/
def recipeGuard (atRecipe : Nat→Routine) (i : Nat) (d : Routine) (D : Word→Word)
    (good : Word→Bool) (inputs : Nat→List Word) (paid : List (List PairReceipt)) : Bool :=
    (paid.length == i+1) && (List.range paid.length).all (fun j=>
      menuCheck (atRecipe j) d D good (inputs j) (paid[j]?.getD []))

theorem recipeGuard_sound (atRecipe : Nat→Routine) (i : Nat) (d : Routine) (D : Word→Word)
    (good : Word→Bool) (inputs : Nat→List Word) (paid : List (List PairReceipt))
    (h : recipeGuard atRecipe i d D good inputs paid=true) (j : Nat) (hj:j≤i) :
    ∀ x∈inputs j, good (searchValue d (D (searchValue (atRecipe j) x)))=false := by
  simp only [recipeGuard,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  exact menu_sound _ _ _ _ _ _ (h.2 j (List.mem_range.mpr (by omega)))

/-- Each required history is an actual clocked native certificate. This
explicit finite check uses existing exactClock and actual checkedRows,
not claimed correctness of an arbitrary trace supplied by the receipt. -/
theorem verified_clock {r : Routine} {F : Word} {c : Cert} {w : Word}
    (h : searchCert r F c=some w)
    (hp : (parseMarked .search r.code).isSome=true) (hf : (unmark F).isSome=true) :
    tau c=(base F)^r.degree := by
  have hh : ∃ C z, fullLast .search r.code F r.degree c=some (C,z) := by
    unfold searchCert at h
    have h0 : ((parseMarked .search r.code).isNone || (unmark F).isNone)=false := by
      cases hs:parseMarked .search r.code <;> cases ht:unmark F <;> simp_all
    rw [h0] at h
    simp only [Bool.false_eq_true,if_false] at h
    cases hlast:fullLast .search r.code F r.degree c with
    | none=>simp [hlast] at h
    | some p=>exact ⟨p.1,p.2,rfl⟩
  obtain ⟨C,z,hc⟩ := hh
  have he : exactClock F r.degree c=true := by
    unfold fullLast at hc
    by_cases h0:exactClock F r.degree c=true
    · exact h0
    · simp [h0] at hc
  exact (exactClock_sound he).2.2

#print axioms pair_sound
#print axioms menu_length
#print axioms menu_sound
#print axioms guard_paid_covers
#print axioms verified_clock
#print axioms recipeGuard_sound
end ATG.PaperII.IndexedGuard2686
