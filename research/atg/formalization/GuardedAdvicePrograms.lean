import GuardedAdviceEncoding

/-! Actual recursively closed extension of GProgram with finitely
supported numeric advice constants. Lowering replaces only leaves,
all existing guarded native/modular/selector semantics are preserved. -/
namespace ATG.GuardedAdvicePrograms
open ATG.GuardedResourcePrograms ATG.GuardedAdviceEncoding
open ATG.CoordinateResourcePrograms (Value getN getS getNS getSS numEnv strEnv primeWord Bound)
open ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.TwoSorted ATG.BoundedSelectorEval ATG.GuardedGateCompiler
open PaperI.Native
noncomputable section

inductive AProgram where
  | base | input | empty | zero | one
  | advice : Nat→AProgram
  | add : AProgram→AProgram→AProgram
  | mul : AProgram→AProgram→AProgram
  | len : AProgram→AProgram
  | nilN | nilS
  | consN : AProgram→AProgram→AProgram
  | consS : AProgram→AProgram→AProgram
  | select : NTerm→Formula→AProgram→AProgram→AProgram
  | comp : Formula→AProgram→AProgram→AProgram→AProgram
  | primePrefix : AProgram→AProgram→AProgram
  | nativePrefix : List Bool→AProgram→AProgram→AProgram

deriving instance Encodable for AProgram

def runA (m : Nat) (H : Nat→Nat) (n : Nat) (X : List Bool) (adv : Nat→Nat) : AProgram→Value
  | .base => .num (n+2)
  | .advice j => .num (adv j)
  | .input => .str (trim X)
  | .empty => .str []
  | .zero => .num 0
  | .one => .num 1
  | .add a b => .num (getN (runA m H n X adv a)+getN (runA m H n X adv b))
  | .mul a b => .num (getN (runA m H n X adv a)*getN (runA m H n X adv b))
  | .len a => .num (getS (runA m H n X adv a)).length
  | .nilN => .nums []
  | .nilS => .strs []
  | .consN a b => .nums (getN (runA m H n X adv a)::getNS (runA m H n X adv b))
  | .consS a b => .strs (getS (runA m H n X adv a)::getSS (runA m H n X adv b))
  | .select t p a b => .num (BoundedSelectorEval.select t p
      (numEnv (runA m H n X adv a)) (strEnv (runA m H n X adv b)))
  | .comp p a b c => .str (trim (BoundedSelectorEval.comp p
      (numEnv (runA m H n X adv a)) (strEnv (runA m H n X adv b)) (getN (runA m H n X adv c))))
  | .primePrefix a b => .str (primeWord m (getN (runA m H n X adv a)) (getS (runA m H n X adv b)))
  | .nativePrefix E a b => .str (guardedWord E (H n) (getN (runA m H n X adv a)) (getS (runA m H n X adv b)))


def support : AProgram→Nat
  | .advice j=>j+1
  | .base | .input | .empty | .zero | .one | .nilN | .nilS=>0
  | .add a b | .mul a b | .consN a b | .consS a b | .select _ _ a b | .primePrefix a b
  | .nativePrefix _ a b=>max (support a) (support b)
  | .len a=>support a
  | .comp _ a b c=>max (max (support a) (support b)) (support c)

def lower : AProgram→GProgram
  | .base=>.base
  | .input=>dataProg
  | .advice j=>adviceProg j
  | .empty=>.empty
  | .zero=>.zero
  | .one=>.one
  | .nilN=>.nilN
  | .nilS=>.nilS
  | .add a b=>.add (lower a) (lower b)
  | .mul a b=>.mul (lower a) (lower b)
  | .len a=>.len (lower a)
  | .consN a b=>.consN (lower a) (lower b)
  | .consS a b=>.consS (lower a) (lower b)
  | .select t p a b=>.select t p (lower a) (lower b)
  | .comp p a b c=>.comp p (lower a) (lower b) (lower c)
  | .primePrefix a b=>.primePrefix (lower a) (lower b)
  | .nativePrefix E a b=>.nativePrefix E (lower a) (lower b)

theorem lower_correct (m : Nat) (H : Nat→Nat) (n r k : Nat) (a : Nat→Nat) (X : Bits)
    (hX : X.length=r) (ha : ∀ j<k,a j≤T r) (t : AProgram) (hk : support t≤k) :
    run m H n (pack r k a X) (lower t)=runA m H n X a t := by
  induction t with
  | base | empty | zero | one | nilN | nilS=>rfl
  | input=>exact dataProg_run _ _ _ _ _ _ _ hX
  | advice j => exact adviceProg_run _ _ _ _ _ _ _ _ (by simpa [support] using hk) (ha _ (by simpa [support] using hk))
  | len a ih=>simp [lower,run,runA,ih hk]
  | add a b ia ib | mul a b ia ib | consN a b ia ib | consS a b ia ib | select _ _ a b ia ib
  | primePrefix a b ia ib | nativePrefix _ a b ia ib=>
    have h0 : support a≤k := (le_max_left _ _).trans hk
    have h1 : support b≤k := (le_max_right _ _).trans hk
    simp [lower,run,runA,ia h0,ib h1]
  | comp p a b c ia ib ic=>
    have h0 : support a≤k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
    have h1 : support b≤k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
    have h2 : support c≤k := (le_max_right _ _).trans hk
    simp [lower,run,runA,ia h0,ib h1,ic h2]

theorem finite_support (m : Nat) (H : Nat→Nat) (n : Nat) (X : Bits) (a b : Nat→Nat)
    (t : AProgram) (h : ∀ j<support t,a j=b j) :
    runA m H n X a t=runA m H n X b t := by
  induction t with
  | base | input | empty | zero | one | nilN | nilS=>rfl
  | advice j=>simp [runA,h j (by simp [support])]
  | len p ih=>simp [runA,ih h]
  | add p q ip iq | mul p q ip iq | consN p q ip iq | consS p q ip iq | select _ _ p q ip iq
  | primePrefix p q ip iq | nativePrefix _ p q ip iq=>
    have h0 : ∀ j<support p,a j=b j := fun j hj=>h j (hj.trans_le (le_max_left _ _))
    have h1 : ∀ j<support q,a j=b j := fun j hj=>h j (hj.trans_le (le_max_right _ _))
    simp [runA,ip h0,iq h1]
  | comp p l q r il iq ir=>
    have h0 : ∀ j<support l,a j=b j := fun j hj=>h j (hj.trans_le ((le_max_left _ _).trans (le_max_left _ _)))
    have h1 : ∀ j<support q,a j=b j := fun j hj=>h j (hj.trans_le ((le_max_right _ _).trans (le_max_left _ _)))
    have h2 : ∀ j<support r,a j=b j := fun j hj=>h j (hj.trans_le (le_max_right _ _))
    simp [runA,il h0,iq h1,ir h2]

theorem lower_polynomial (m : Nat) (H : Nat→Nat) (t : AProgram) :
    ∃ e,∀ n r k (X : Bits) (a : Nat→Nat), X.length=r→
      support t≤k→(∀ j<k,a j≤T r)→packSize r k≤n+2→
      Bound ((n+2)^e) (runA m H n X a t) := by
  obtain ⟨e,he⟩ := run_polynomial m H (lower t)
  refine ⟨e,?_⟩
  intro n r k X a hX hk ha hp
  rw [←lower_correct m H n r k a X hX ha t hk]
  exact he n _ (by rwa [pack_length])

#print axioms lower_correct
#print axioms finite_support
#print axioms lower_polynomial
end
end ATG.GuardedAdvicePrograms
