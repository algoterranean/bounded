import SevenNativeTheory2423

namespace ATG.PaidAdaptive2623
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVBoundedInduction
open ATG.BinaryPVInheritedInduction ATG.SevenNativeTheory2423 ATG.BinaryPVOpenInduction
noncomputable section

theorem closeAll_elim (M : Structure) : {n : Nat} → (p : Form n) →
    Holds M Fin.elim0 (closeAll p) → ∀ x : Env M n, Holds M x p
  | 0, p, h, x => by
    have e : x = Fin.elim0 := funext fun j => Fin.elim0 j
    simpa [e, closeAll] using h
  | n+1, p, h, x => by
    have h' := closeAll_elim M (.all p) h (fun j => x j.succ)
    have h'' := h' (x 0)
    have e : extend (x 0) (fun j => x j.succ) = x := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    rw [e] at h''
    exact h''

def Prefix (M : Structure) {n : Nat} (check : OpenFormula (n+2))
    (bound : Term (n+1)) (x : Env M n) (y : M.Carrier) : Prop :=
  ∃ w : M.Carrier, M.le w (value M bound (extend y x)) ∧
      Holds M (extend w (extend y x)) (embedOpen check)

theorem strict_prefix_total (M : Structure) (hM : Models M S2PlusExtra)
    {n : Nat} (check : OpenFormula (n+2)) (bound : Term (n+1)) (x : Env M n)
    (base : Prefix M check bound x (zeroM M))
    (append : ∀ y, Prefix M check bound x (halfM M y) → Prefix M check bound x y) :
    ∀ y, Prefix M check bound x y := by
  let p : BForm (n+1) := .someLE bound (.openF check)
  have hp : SigmaOne p := .someLE bound (.sharp (.openF check))
  have ax : S2PlusExtra (closeAll (bpind p)) := Or.inr ⟨n,p,hp,rfl⟩
  have h := (bpind_sem M p x).mp (closeAll_elim M _ (hM.2 _ ax) x)
  have eq (y : M.Carrier) : Holds M (extend y x) (bEmbed p) ↔
      Prefix M check bound x y := some_sem M _ _ _
  intro y
  exact (eq y).mp (h ((eq _).mpr base) (fun z hz => (eq z).mpr (append z ((eq _).mp hz))) y)

-- Sound certificate sign ensures identical deterministic successor, not a
-- claim that an arbitrary model has the required certificates.
theorem replay_eq {S : Type} {C : Type} (query : S → Nat)
    (answer : Nat → Bool) (cert : Nat → Bool → C → Prop)
    (sound : ∀ q b c, cert q b c → b = answer q)
    (next : S → Bool → S) (s : S) (b : Bool) (c : C)
    (h : cert (query s) b c) :
    next s b = next s (answer (query s)) := by rw [sound _ _ _ h]

theorem trace_eq {S : Type} {C : Type} (query : S → Nat) (answer : Nat → Bool)
    (cert : Nat → Bool → C → Prop) (sound : ∀ q b c, cert q b c → b = answer q)
    (next : S → Bool → S) (s : Nat → S) (b : Nat → Bool) (c : Nat → C)
    (t : Nat → S) (initial : s 0 = t 0)
    (valid : ∀ i, cert (query (s i)) (b i) (c i))
    (step : ∀ i, s (i+1) = next (s i) (b i))
    (actual : ∀ i, t (i+1) = next (t i) (answer (query (t i)))) :
    ∀ i, s i = t i := by
  intro i
  induction i with
  | zero => exact initial
  | succ i ih =>
    have hs := sound (query (s i)) (b i) (c i) (valid i)
    rw [step, hs, actual, ih]

#print axioms closeAll_elim
#print axioms strict_prefix_total
#print axioms replay_eq
#print axioms trace_eq
end
