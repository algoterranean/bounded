import GuardedGateNetwork
import GuardedGateFamilies
import GuardedRationalScales
import MixedPortfolioLower

/-! Actual family separation at a chosen subpower input dimension inside
the much larger polynomial host. It applies to any genuine guarded gate
family, including the actual native prefix realizers. No candidate
checker or model is presumed available. -/
namespace ATG.GuardedGateCompiler
open ATG.GuardedGateNetwork ATG.GuardedRationalScales ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.ResidueCharacterApprox ATG.CoordinateResourcePrograms
noncomputable section

theorem polynomial_host_bound {C e L A t K H : Nat}
    (ht : 1≤t) (hAL : A≤L)
    (hK : K≤(2^(t^L)+2)^e) (hH : H≤2^(C*t^A)) :
    K+H+2≤2^((2*e+C+3)*t^L) := by
  let v:=t^L
  have hv : 1≤v := Nat.pow_pos (by omega)
  have hx : 2^(t^L)+2≤2^(2*t^L) := by
    have h2 : 2≤2^v := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hv
    have hpow : v+1≤2*v := by omega
    calc
      _ ≤ 2^v*2 := by change 2^v+2≤_; omega
      _ = 2^(v+1) := by rw [pow_succ]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hpow
  have hK' : K≤2^(2*e*t^L) := hK.trans (by
    calc
      _ ≤ (2^(2*t^L))^e := Nat.pow_le_pow_left hx _
      _ = _ := by rw [←pow_mul]; congr 1; ring)
  have hH' : H≤2^(C*t^L) := hH.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) hAL)))
  let w := (2*e+C+1)*t^L
  have hw : 1≤w := Nat.mul_pos (by omega) (by exact hv)
  have hkW : K≤2^w := hK'.trans (Nat.pow_le_pow_right (by decide) (by dsimp [w]; exact Nat.mul_le_mul_right _ (by omega)))
  have hhW : H≤2^w := hH'.trans (Nat.pow_le_pow_right (by decide) (by dsimp [w]; exact Nat.mul_le_mul_right _ (by omega)))
  have hpW : 2≤2^w := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hw
  calc
    _≤4*2^w := by omega
    _=2^(w+2) := by rw [pow_add]; ring
    _≤_ := Nat.pow_le_pow_right (by decide) (by
      dsimp [w]
      have h : 2≤2*t^L := by omega
      calc
        _≤(2*e+C+1)*t^L+2*t^L := Nat.add_le_add_left h _
        _=_ := by ring)

theorem impossible_guarded_family (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (C A B L : Nat) (hA : 1≤A) (hAB : A<B) (hBL : B<L)
    (H : Nat→Nat) (hH : ∀ t,1≤t→H (2^(t^L))≤2^(C*t^A))
    {P : Nat→List Bool→Unit→Prop} (F : Family p H P) :
    ∃ t₀,∀ t≥t₀,
      ¬ ∀ X : List Bool, X.length=2^(t^B)+q →
        (P (2^(t^L)) X () ↔ weight (ATGPaperIIIModSyntax.inputBits X (2^(t^B)+q))%q=0) := by
  obtain ⟨e,he⟩ := F.growth
  let C' := 2*e+C+3
  obtain ⟨t₀,hN⟩:=eventual_guarded_gate_impossible_fin p q hpq C' A B L F.D hA hAB
  refine ⟨max (max t₀ 2) (q+1),fun t ht htrue=>?_⟩
  have ht0 : t₀≤t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht2 : 2≤t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have hqt : q<t := (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans ht)
  let n := 2^(t^L)
  let r := 2^(t^B)
  have hlen : r+q≤n+2 := by
    have h := target_guard (b:=1) (e:=1) (B:=B) (L:=L)
      (by omega) hBL (by simpa using hBL) ht2 hqt (by simpa using ht2)
    exact h.1.trans (by omega)
  let R : Nat→Nat→Option (Fin (r+q)) := fun j i=>if j=0 then
    if hi:i<r+q then some ⟨i,hi⟩ else none else none
  have hFan : F.fan n≤(2^(t^L)+2)^e := he n
  have hSmall : H n≤2^(C*t^A) := hH t (by omega)
  have hbound : F.fan n+H n+2≤2^(C'*t^L) :=
    polynomial_host_bound (by omega) (by omega) hFan hSmall
  have hSmall' : H n≤2^(C'*t^A) :=
    hSmall.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by dsimp [C']; omega)))
  apply hN t ht0 (F.fan n) (H n) r hbound hSmall' le_rfl
    (F.gate n ()) R (F.depth_ok n ()) (F.fan_ok n ()) (F.small_ok n ())
  intro x
  let X := List.ofFn x
  have hX : X.length=r+q := by simp [X]
  have hslot : (fun j i=>∃ a,R j i=some a ∧ x a=true) = inputBits X := by
    funext j i
    apply propext
    unfold inputBits R
    by_cases hj:j=0
    · simp only [hj,if_true,true_and]
      by_cases hi:i<r+q
      · simp only [dif_pos hi,Option.some.injEq,exists_eq_left']
        change x ⟨i,hi⟩ = true ↔ rawBit i X
        exact (show ATGPaperIIIModSyntax.inputBits X (r+q) ⟨i,hi⟩ = true ↔ x ⟨i,hi⟩=true from by
          rw [ATG.MixedPortfolioLower.ofFn_bits]).symm
      · constructor
        · simp [hi]
        · intro h; exact (hi (by have := rawBit_lt h; simpa [X] using this)).elim
    · simp [hj]
  rw [hslot,F.correct n X (hX ▸ hlen) ()]
  change P n X () ↔ weight x%q=0
  have hinput : ATGPaperIIIModSyntax.inputBits X (r+q)=x :=
    funext (ATG.MixedPortfolioLower.ofFn_bits x)
  exact (htrue X hX).trans (by rw [hinput])

#print axioms polynomial_host_bound
#print axioms impossible_guarded_family
end
end ATG.GuardedGateCompiler
