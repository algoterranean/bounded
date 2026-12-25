import PaperIIIActualMixedSpectrum
import PaperIIIActualKClosedLattice

/-! Explicit closed-sentence deduction for manuscript Theorem
    thm:powercrt. The earlier internal witness-composition theorems apply
    in every actual V0 model; here the theorem conclusion is a single
    actual object-language biconditional, not merely a metatheoretic
    inclusion between axiom sets. -/
namespace ATGPaperIIIActualMixedCut

open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIICNBareNative ATG.PaperIIICatalan
noncomputable section

def closedNativeGrant (m a d:Nat) : FullFormula :=
  universalClose (guardedNativeGrant a d m)

def closedBiconditional (p q:FullFormula) : FullFormula :=
  .and (.implies p q) (.implies q p)

theorem closedNativeGrant_holds (M:Model) (m a d:Nat) (n:NEnv M) (s:SEnv M) :
    Holds M n s (closedNativeGrant m a d) ↔
      ∀ ν:NEnv M,∀ σ:SEnv M,Holds M ν σ (pureNativeH m a d) := by
  constructor
  · intro h ν σ
    exact universalClose_elim M _ n ν s σ h
  · intro h
    exact close_from_all M _ h n s

theorem closedBiconditional_holds (M:Model) (n:NEnv M) (s:SEnv M) (p q:FullFormula) :
    Holds M n s (closedBiconditional p q) ↔
      (Holds M n s p ↔ Holds M n s q) := by
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

/-- Exact single-prime-power biconditional of the actual named old-language
    native trace grants, valid also for any fixed positive modulus. -/
theorem flagship_prime_power_biconditional (m e a d:Nat) (hm:0<m) :
    Provable V0.Axiom
      (closedBiconditional (closedNativeGrant (m^(e+1)) a d)
        (closedNativeGrant m a d)) := by
  apply (literal_complete _ _).mpr
  intro M HM n s
  apply (closedBiconditional_holds M n s _ _).mpr
  rw [closedNativeGrant_holds,closedNativeGrant_holds]
  exact pureNative_power M HM m e a d hm

/-- Exact two-factor biconditional (actual product composition works
    for any two fixed positive moduli, not just coprime ones). -/
theorem flagship_product_biconditional (m k a d:Nat) (hm:0<m) (hk:0<k) :
    Provable V0.Axiom
      (closedBiconditional (closedNativeGrant (m*k) a d)
        (.and (closedNativeGrant m a d) (closedNativeGrant k a d))) := by
  apply (literal_complete _ _).mpr
  intro M HM n s
  apply (closedBiconditional_holds M n s _ _).mpr
  change Holds M n s (closedNativeGrant (m*k) a d) ↔
    Holds M n s (closedNativeGrant m a d) ∧ Holds M n s (closedNativeGrant k a d)
  rw [closedNativeGrant_holds,closedNativeGrant_holds,closedNativeGrant_holds]
  exact pureNative_product M HM m k a d hm hk

theorem actualConjunction_holds (M:Model) (n:NEnv M) (s:SEnv M) (L:List FullFormula) :
    Holds M n s (conjunction L) ↔ ∀ p∈L,Holds M n s p := by
  induction L with
  | nil=>simp [conjunction,Holds]
  | cons p L ih=>simp [conjunction,Holds,ih]

theorem positive_list_product (L:List Nat) (h:∀ m∈L,0<m) : 0<L.prod := by
  induction L with
  | nil=>simp
  | cons m L ih=>
    exact Nat.mul_pos (h m (by simp)) (ih (fun k hk=>h k (by simp [hk])))

/-- List induction over nonempty separately fixed moduli; no variable
    modulus is quantified inside the arithmetic language. -/
theorem actual_list_product_holds (M:Model) (HV:Satisfies M V0.Axiom)
    (a d:Nat) (L:List Nat) (hne:L≠[]) (hpos:∀ m∈L,0<m)
    (n:NEnv M) (s:SEnv M) :
    Holds M n s (closedNativeGrant L.prod a d) ↔
      ∀ m∈L,Holds M n s (closedNativeGrant m a d) := by
  induction L with
  | nil=>exact (hne rfl).elim
  | cons m L ih=>
    cases L with
    | nil=>simp
    | cons k K=>
      have hm:0<m:=hpos m (by simp)
      have hL:∀ x∈k::K,0<x:=fun x hx=>hpos x (List.mem_cons_of_mem _ hx)
      have hp:=positive_list_product _ hL
      have he: Holds M n s (closedNativeGrant (m*(k::K).prod) a d) ↔
          Holds M n s (closedNativeGrant m a d) ∧ Holds M n s (closedNativeGrant (k::K).prod a d) := by
        rw [closedNativeGrant_holds,closedNativeGrant_holds,closedNativeGrant_holds]
        exact pureNative_product M HV m (k::K).prod a d hm hp
      rw [List.prod_cons,he,ih (by simp) hL]
      simp only [List.forall_mem_cons]

/-- Exact manuscript prime-factor biconditional, with arbitrary finite
    nonempty input list of positive fixed factors. Specializing to the
    list of prime powers and using the first theorem yields thm:powercrt. -/
theorem flagship_finite_product_biconditional (a d:Nat) (L:List Nat)
    (hne:L≠[]) (hpos:∀ m∈L,0<m) :
    Provable V0.Axiom (closedBiconditional (closedNativeGrant L.prod a d)
      (conjunction (L.map (fun m=>closedNativeGrant m a d)))) := by
  apply (literal_complete _ _).mpr
  intro M HM n s
  apply (closedBiconditional_holds M n s _ _).mpr
  rw [actual_list_product_holds M HM a d L hne hpos,actualConjunction_holds]
  simp only [List.mem_map]
  constructor
  · intro h p hp
    obtain ⟨m,hm,rfl⟩:=hp
    exact h m hm
  · intro h m hm
    exact h _ ⟨m,hm,rfl⟩

def exponentFactor (x:Nat×Nat) : Nat := x.1^(x.2+1)

/-- The exact finite prime-factor version without an external composition
    gap: replace each separately fixed prime power by its base grant.
    Primality/distinctness may be supplied externally; positivity alone
    suffices for the actual internal composition mechanism. -/
theorem flagship_prime_factor_biconditional (a d:Nat) (P:List (Nat×Nat))
    (hne:P≠[]) (hpos:∀ x∈P,0<x.1) :
    Provable V0.Axiom (closedBiconditional
      (closedNativeGrant (P.map exponentFactor).prod a d)
      (conjunction (P.map (fun x=>closedNativeGrant x.1 a d)))) := by
  apply (literal_complete _ _).mpr
  intro M HM n s
  apply (closedBiconditional_holds M n s _ _).mpr
  have hne':P.map exponentFactor≠[]:=by simpa using hne
  have hp':∀ m∈P.map exponentFactor,0<m := by
    intro m hm
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hm
    exact Nat.pow_pos (hpos x hx)
  rw [actual_list_product_holds M HM a d _ hne' hp',actualConjunction_holds]
  have hx (x:Nat×Nat) (h:x∈P) :
      Holds M n s (closedNativeGrant (exponentFactor x) a d) ↔
        Holds M n s (closedNativeGrant x.1 a d) := by
    rw [closedNativeGrant_holds,closedNativeGrant_holds]
    exact pureNative_power M HM x.1 x.2 a d (hpos x h)
  constructor
  · intro H z hz
    obtain ⟨x,h,rfl⟩:=List.mem_map.mp hz
    exact (hx x h).mp (H _ (List.mem_map.mpr ⟨x,h,rfl⟩))
  · intro H m hm
    obtain ⟨x,h,rfl⟩:=List.mem_map.mp hm
    exact (hx x h).mpr (H _ (List.mem_map.mpr ⟨x,h,rfl⟩))

#print axioms closedNativeGrant_holds
#print axioms closedBiconditional_holds
#print axioms flagship_prime_power_biconditional
#print axioms flagship_product_biconditional
#print axioms actualConjunction_holds
#print axioms positive_list_product
#print axioms actual_list_product_holds
#print axioms flagship_finite_product_biconditional
#print axioms flagship_prime_factor_biconditional
end
end ATGPaperIIIActualMixedCut
