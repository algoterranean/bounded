import PaperIVNativeCounting1088
import PaperIVVerifierTableau1088
namespace ATG.PaperIVNativeTableauCount1088
open PNP.TM PNP.Complexity PNP.Strings
open ATG.PaperIVNativeCounting1088 ATG.PaperIVVerifier1088

def width (V : ClockVerifier) (x : List Bool) :=
  PNP.Complexity.Polynomial.eval V.width x.length

def AcceptedBits (V : ClockVerifier) (x : List Bool) :=
  {w : Fin (width V x) → Bool // clockAccept V x (List.ofFn w)=true}

def acceptedBitsEquiv (V : ClockVerifier) (x : List Bool) :
    {w : List Bool // w.length=width V x ∧ clockAccept V x w=true} ≃
    AcceptedBits V x where
  toFun w := ⟨fun i => w.val.get (Fin.cast w.property.1.symm i),
    by
      have h : List.ofFn (fun i : Fin (width V x) => w.val.get (Fin.cast w.property.1.symm i))=w.val := by
        apply List.ext_get
        · simp [w.property.1]
        · intro i h₁ h₂
          simp
      rw [h]; exact w.property.2⟩
  invFun w := ⟨List.ofFn w.val,by simp,w.property⟩
  left_inv w := by
    apply Subtype.ext
    apply List.ext_get
    · simp [w.property.1]
    · intro i h₁ h₂
      simp
  right_inv w := by
    apply Subtype.ext
    funext i
    simp

theorem count_acceptedBits (V : ClockVerifier) (x : List Bool) :
    nativeCount V x=Nat.card (AcceptedBits V x) := by
  rw [nativeCount,ATG.PaperIVFixedWitness1088.count_card]
  exact Nat.card_congr (acceptedBitsEquiv V x)

/-- The computation rows are real native rows and use exactly the
width determined by x and its fixed certificate. Free padding bits
do not occur in these tableau certificates. -/
def Tableaus (V : ClockVerifier) (x : List Bool) :=
  Σ w : Fin (width V x) → Bool,
    {R : Fin (clockBudget V x+1) →
        Row V.states ((verifierInput x w).length+clockBudget V x) //
      Valid V.tm (verifierInput x w) (clockBudget V x) R ∧
        (R (Fin.last (clockBudget V x))).state.isAccept=true}

def tableausEquiv (V : ClockVerifier) (x : List Bool) :
    AcceptedBits V x ≃ Tableaus V x where
  toFun w := by
    let R := rows V.tm (verifierInput x w.val) (clockBudget V x)
    have hv : Valid V.tm (verifierInput x w.val) (clockBudget V x) R := rows_valid _ _ _
    have ha : (R (Fin.last (clockBudget V x))).state.isAccept=true :=
      (tableau_accept_iff _ _ _ _ hv).2 ((clockAccept_iff V x (List.ofFn w.val)).1 w.property)
    exact ⟨w.val,⟨R,hv,ha⟩⟩
  invFun v := ⟨v.1, (clockAccept_iff V x (List.ofFn v.1)).2
    ((tableau_accept_iff _ _ _ _ v.2.property.1).1 v.2.property.2)⟩
  left_inv w := Subtype.ext rfl
  right_inv v := by
    rcases v with ⟨w,R,hR,ha⟩
    have he := valid_rows_unique V.tm (verifierInput x w) (clockBudget V x) R hR
    subst R
    rfl

theorem nativeCount_tableaus (V : ClockVerifier) (x : List Bool) :
    nativeCount V x=Nat.card (Tableaus V x) := by
  rw [count_acceptedBits]
  exact Nat.card_congr (tableausEquiv V x)

#print axioms count_acceptedBits
#print axioms nativeCount_tableaus
end ATG.PaperIVNativeTableauCount1088
