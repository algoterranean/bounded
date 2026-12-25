import MixedProgramCompiler
import MixedGateModLower
import CoordinateNativeModTransfer

/-! Conditional on actual candidate bit and checker gate realizers, finite
portfolio avoidance is forced by the prime-modular gate lower bound.
No witness-finding or unverified agreement is used. -/
namespace ATG.MixedPortfolioLower
open ATG.MixedGateCompiler ATG.MixedGateNetwork ATG.CoordinateResourcePrograms
open ATG.CanonicalStrings ATG.NonstandardStrings ATGPaperIIIModSyntax ATGPaperIIIModTheory
open ATG.ResidueCharacterApprox BigOperators
noncomputable section

theorem prefix_sum {m r : Nat} {xs : Fin r→Bool}
    (P : ATGPaperIIITrace.Prefix m r xs) (j : Fin (r+1)) :
    (P.row j).val = (∑ i ∈ Finset.range j.val,
      if h:i<r then ATGPaperIIITrace.bitNat (xs ⟨i,h⟩) else 0)%m := by
  induction j using Fin.induction with
  | zero => simpa using P.init
  | succ i ih =>
    have hi : i.val<r := i.isLt
    rw [P.update i,ih]
    simp only [Fin.val_succ,Fin.val_castSucc,Finset.sum_range_succ,dif_pos hi,Nat.mod_add_mod]

theorem actual_final_bit (m r : Nat) (hm : 0<m) (X Z : List Bool)
    (H : ModLocal m r (trim X) Z) :
    rawBit (r*m) Z ↔ weight (ATGPaperIIIModSyntax.inputBits X r)%m=0 := by
  classical
  obtain ⟨P,hP⟩ := modLocal_prefix_exact H
  have he := hP (Fin.last r) 0 hm
  change rawBit (r*m) Z ↔ _ at he
  rw [he,prefix_sum]
  simp only [Fin.val_last]
  have hs : (∑ i ∈ Finset.range r, if h:i<r then ATGPaperIIITrace.bitNat
      (ATGPaperIIIModSyntax.inputBits (trim X) r ⟨i,h⟩) else 0) =
      weight (ATGPaperIIIModSyntax.inputBits X r) := by
    rw [←Fin.sum_univ_eq_sum_range]
    simp only [Fin.isLt,dif_pos]
    unfold weight
    calc
      _ = ∑ i : Fin r,if ATGPaperIIIModSyntax.inputBits X r i=true then (1:Nat) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hb : ATGPaperIIIModSyntax.inputBits (trim X) r i =
            ATGPaperIIIModSyntax.inputBits X r i := by
          apply Bool.eq_iff_iff.mpr
          exact trim_bit X i.val
        rw [hb]
        cases ATGPaperIIIModSyntax.inputBits X r i <;> rfl
      _ = _ := by simpa using (Finset.sum_boole (R:=Nat) (fun i : Fin r=>ATGPaperIIIModSyntax.inputBits X r i=true) Finset.univ)

  rw [hs]

theorem ofFn_bits {L : Nat} (x : Fin L→Bool) (i : Fin L) :
    ATGPaperIIIModSyntax.inputBits (List.ofFn x) L i=x i := by
  simp [ATGPaperIIIModSyntax.inputBits,List.getD_eq_getElem?_getD,i.isLt]

/-- The fixed term bound uses scale n, exactly L=n+2. The realizing gate
may depend on n and descriptor but not on the actual Boolean input. -/
theorem impossible_full_family (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {P : Nat→List Bool→Unit→Prop} (F : Family p P) :
    ∃ N₀,∀ n≥N₀,¬ ∀ X : List Bool, X.length≤n+2 →
      (P n X () ↔ weight (ATGPaperIIIModSyntax.inputBits X (n+2))%q=0) := by
  obtain ⟨e,he⟩ := F.growth
  have hGrow : ∀ n, F.fan n+2≤3*((n+2)+1)^e := by
    intro n
    have h := he n
    have h' : (n+2)^e≤((n+2)+1)^e := Nat.pow_le_pow_left (by omega) _
    have hp : 1≤((n+2)+1)^e := Nat.pow_pos (by omega)
    omega
  obtain ⟨N₀,hN⟩ := eventual_mixed_mod_impossible_fin p q hpq 3 e F.D
  refine ⟨N₀,fun n hn htrue=>?_⟩
  let L:=n+2
  let R : Nat→Nat→Option (Fin L) := fun j i=>if j=0 then
    if h:i<L then some ⟨i,h⟩ else none else none
  apply hN L (by omega) (F.fan n) (F.gate n ()) R (hGrow n) (F.depth_ok n ()) (F.fan_ok n ())
  intro x
  let X := List.ofFn x
  have hX : X.length≤n+2 := by simp [X,L]
  have hslot : (fun j i=>∃ a,R j i=some a ∧ x a=true) =
      ATG.MixedGateCompiler.inputBits X := by
    funext j i
    apply propext
    unfold ATG.MixedGateCompiler.inputBits R
    by_cases hj:j=0
    · simp only [hj,if_true,true_and]
      by_cases hi:i<L
      · simp only [dif_pos hi,Option.some.injEq,exists_eq_left']
        change x ⟨i,hi⟩ = true ↔ rawBit i X
        exact (show ATGPaperIIIModSyntax.inputBits X L ⟨i,hi⟩ = true ↔ x ⟨i,hi⟩=true from by rw [ofFn_bits]).symm
      · constructor
        · simp [hi]
        · intro h; exact (hi (by have := rawBit_lt h; simpa [X] using this)).elim
    · simp [hj]
  rw [hslot,F.correct n X hX (),htrue X hX]
  have hinput : ATGPaperIIIModSyntax.inputBits X (n+2)=x := funext (ofFn_bits x)
  rw [hinput]

def checkedZeroFamily (p q : Nat) (hq : 0<q) (t : Program)
    (F : Family p (fun n X w=>rawBit w (getS (run p n X t)))) :
    Family p (fun n X (_ : Unit)=>ModLocal q (n+2) (trim X) (getS (run p n X t)) ∧
      rawBit ((n+2)*q) (getS (run p n X t))) := by
  classical
  let N : Nat→List Bool→Nat→Nat := fun n _ _=>n+2
  let S : Nat→List Bool→Nat→List Bool := fun n X j=>if j=0 then trim X else getS (run p n X t)
  let A : NumF p N := Family.static (fun n (z : Nat×Nat)=>z.2=n+2)
  let U : Family p (fun n X w=>rawBit w (trim X)) :=
    (Family.input p).congr (fun n X hx w=>(trim_bit X w).symm)
  let T : StrF p S := (Family.choose (fun _ (z : Nat×Nat)=>decide (z.1=0))
      (U.reindex (fun _ (z : Nat×Nat)=>z.2)) (F.reindex (fun _ (z : Nat×Nat)=>z.2))).congr (by
    intro n X hx z
    simp only [S,decide_eq_true_eq]; split <;> simp_all)
  let L n := n+2+budget p n t
  have hL : Growth L := growth_add growth_base (budget_growth p t)
  have hn : ∀ n X,X.length≤n+2→∀ j,N n X j≤L n := by
    intro n X hx j; dsimp [N,L]; omega
  have hs : ∀ n X,X.length≤n+2→∀ j,Canon (S n X j) ∧ (S n X j).length≤L n := by
    intro n X hx j
    unfold S
    split
    · exact ⟨trim_canon _,(trim_length X).trans (hx.trans (by dsimp [L]; omega))⟩
    · obtain ⟨hc,hb⟩ := bound_getS (run_bound p n X hx t)
      exact ⟨hc,hb.trans (by dsimp [L]; omega)⟩
  let E := evalF A T (modFormula q) L hL hn hs
  let E' := E.congr (fun n X hx _=>by
    change ATG.TwoSorted.Eval PaperI.NativeFormula.listModel (fun _=>n+2)
      (fun j=>if j=0 then trim X else getS (run p n X t)) (modFormula q) ↔ _
    exact modFormula_semantics q (n+2) (trim X) _ hq)
  exact E'.both (F.reindex (fun n (_ : Unit)=>(n+2)*q))

theorem growth_sum {k : Nat} (f : Fin k→Nat→Nat) (h : ∀ i,Growth (f i)) :
    Growth (fun n=>∑ i,f i n) := by
  classical
  have hh : ∀ s : Finset (Fin k),Growth (fun n=>∑ i ∈ s,f i n) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using growth_const 0
    | insert a s ha ih =>
      simpa [Finset.sum_insert ha] using growth_add (h a) ih
  exact hh Finset.univ

def familyUnion {p k : Nat} {P : Fin k→Nat→List Bool→Unit→Prop}
    (F : ∀ i,Family p (P i)) : Family p (fun n X a=>∃ i,P i n X a) where
  gate n a := .any k (fun j=>(F j).gate n a)
  D := Finset.univ.sup (fun j=>(F j).D)+1
  fan n := k+∑ j,(F j).fan n
  growth := growth_add (growth_const k) (growth_sum (fun j=>(F j).fan) (fun j=>(F j).growth))
  depth_ok n a := fun j=>depth_le (Finset.le_sup (f:=fun j=>(F j).D) (Finset.mem_univ j)) _ ((F j).depth_ok n a)
  fan_ok n a := ⟨by omega,fun j=>fan_mono (by
    have h : (F j).fan n≤∑ i,(F i).fan n := Finset.single_le_sum (f:=fun i : Fin k=>(F i).fan n) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
    omega) _ ((F j).fan_ok n a)⟩
  correct n X hx a := by
    change (∃ i,holds p (ATG.MixedGateCompiler.inputBits X) ((F i).gate n a))↔_
    exact exists_congr (fun i=>(F i).correct n X hx a)

theorem finite_portfolio_avoidance (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) (k : Nat) :
    ∃ N₀,∀ n≥N₀,∃ X : List Bool, X.length≤n+2 ∧ ∀ j<k,
        ¬ ModLocal q (n+2) (trim X) (getS (run p n X (programAt j))) := by
  classical
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  let F := familyUnion (fun i : Fin k=>
    checkedZeroFamily p q hq (programAt i.val) (programCompiler p hp (programAt i.val)).str)
  obtain ⟨N₀,hN⟩ := impossible_full_family p q hpq F
  refine ⟨N₀,fun n hn=>?_⟩
  by_contra! h
  apply hN n hn
  intro X hx
  change (∃ i : Fin k,ModLocal q (n+2) (trim X) (getS (run p n X (programAt i.val))) ∧
    rawBit ((n+2)*q) (getS (run p n X (programAt i.val)))) ↔ _
  constructor
  · rintro ⟨i,hi,hb⟩
    exact (actual_final_bit q (n+2) hq X _ hi).mp hb
  · intro hz
    obtain ⟨j,hj,hv⟩ := h X hx
    exact ⟨⟨j,hj⟩,hv,(actual_final_bit q (n+2) hq X _ hv).mpr hz⟩

theorem actual_finite_avoidance (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    FiniteAvoidance p q := by
  intro k
  obtain ⟨N₀,hN⟩ := finite_portfolio_avoidance p q hpq k
  exact (ATG.NonstandardArithmetic.eventually_above N₀).mono (fun n hn=>hN n (Nat.le_of_lt hn))

theorem opposite_prime_independence (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ¬ ATG.TwoSorted.FullFormula.Provable (ModTheory p) (MOD q) ∧
    ¬ ATG.TwoSorted.FullFormula.Provable (ModTheory p) (.not (MOD q)) :=
  opposite_mod_independence_of_avoidance p q (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos
    (actual_finite_avoidance p q hpq)

theorem opposite_prime_native_independence (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ¬ ATG.TwoSorted.FullFormula.Provable (NativeModTheory p) (ATGPaperIIINativeOnly.nativeOnly q) ∧
    ¬ ATG.TwoSorted.FullFormula.Provable (NativeModTheory p) (.not (ATGPaperIIINativeOnly.nativeOnly q)) :=
  native_independence_of_avoidance p q (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos
    (actual_finite_avoidance p q hpq)

#print axioms prefix_sum
#print axioms actual_final_bit
#print axioms ofFn_bits
#print axioms impossible_full_family
#print axioms growth_sum
#print axioms checkedZeroFamily
#print axioms familyUnion
#print axioms finite_portfolio_avoidance
#print axioms actual_finite_avoidance
#print axioms opposite_prime_independence
#print axioms opposite_prime_native_independence
end
end ATG.MixedPortfolioLower
