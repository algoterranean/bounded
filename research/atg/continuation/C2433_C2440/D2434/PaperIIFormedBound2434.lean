import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import BinaryPVFormation
import PNP.Complexity.ForwardNP.Foundations

/-! Uniform polynomial bit-length bounds for every fixed actually
formed numerical term. No inference from mere output length to
machine runtime is made; this separate lemma supplies the ordinary
certificate-length bound. -/
namespace ATG.PaperII.FormedBound2434
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.CanonicalStrings
open PNP.Complexity PNP.Strings
noncomputable section
set_option maxHeartbeats 1000000

def SizeBound {n : Nat} (f : Args n → Nat) : Prop :=
  ∃ d : Nat, ∀ (L : Nat) (x : Args n), (∀ j, (x j).size ≤ L) →
    (f x).size ≤ (L+2)^d

theorem sizeBound_comp {n m : Nat} (f : Args m → Nat) (gs : Fin m → Args n → Nat)
    (hf : SizeBound f) (hg : ∀ j, SizeBound (gs j)) :
    SizeBound (fun x=>f (fun j=>gs j x)) := by
  obtain ⟨d,hd⟩:=hf
  let deg := fun j=>Classical.choose (hg j)
  let D := (Finset.univ.sup deg)+1
  refine ⟨(D+1)*d,?_⟩
  intro L x hx
  have hG : ∀ j, (gs j x).size≤(L+2)^D := by
    intro j
    have h1:=Classical.choose_spec (hg j) L x hx
    have h2:deg j≤D := by
      unfold D
      exact (Finset.le_sup (f:=deg) (Finset.mem_univ j)).trans (by omega)
    exact h1.trans (Nat.pow_le_pow_right (by omega) h2)
  have hF:=hd ((L+2)^D) (fun j=>gs j x) hG
  have hD:1≤D:=by unfold D;omega
  have hpow:2≤(L+2)^D := by
    have h := Nat.pow_le_pow_right (show 0<L+2 by omega) hD
    simpa using (show 2≤(L+2)^1 from by simp) |>.trans h
  rw [pow_mul]
  refine hF.trans (Nat.pow_le_pow_left ?_ d)
  rw [pow_succ (L+2) D]
  nlinarith

mutual
theorem code_size_bound : {n : Nat} → (c : Code n) → SizeBound (evalCode c)
  | _, .zero => ⟨0,fun _ _ _=>by simp [evalCode]⟩
  | _, .succ => ⟨1,fun L x hx=>by
    change (x 0+1).size ≤ _
    have h:=size_succ_bound (x 0)
    rw [pow_one]
    have hh:=hx 0
    omega⟩
  | _, .add => ⟨2,fun L x hx=>by
    change (x 0+x 1).size≤_
    have h:=size_add_bound (x 0) (x 1)
    have h0:=hx 0
    have h1:=hx 1
    nlinarith [show (L+2)^2=L*L+4*L+4 by ring]⟩
  | _, .mul => ⟨2,fun L x hx=>by
    change (x 0*x 1).size≤_
    have h:=size_mul_bound (x 0) (x 1)
    have h0:=hx 0
    have h1:=hx 1
    nlinarith [show (L+2)^2=L*L+4*L+4 by ring]⟩
  | _, .len => ⟨1,fun L x hx=>by
    change (x 0).size.size≤_
    have h:=size_self_le (x 0).size
    rw [pow_one]
    have hh:=hx 0
    omega⟩
  | _, .msp => ⟨1,fun L x hx=>by
    change (msp (x 0) (x 1)).size≤_
    have h:=Nat.size_le_size (Nat.div_le_self (x 0) (2^(x 1)))
    change (msp (x 0) (x 1)).size≤(x 0).size at h
    rw [pow_one]
    exact h.trans ((hx 0).trans (by omega))⟩
  | _, .smash => ⟨2,fun L x hx=>by
    change (smash (x 0) (x 1)).size ≤_
    rw [smash,Nat.size_pow]
    have hm:=Nat.mul_le_mul (hx 0) (hx 1)
    nlinarith [show (L+2)^2=L*L+4*L+4 by ring]⟩
  | _, .compose t => term_size_bound t
  | _, .notation g h0 h1 b => by
    obtain ⟨d,hd⟩:=code_size_bound b
    refine ⟨d,fun L x hx=>?_⟩
    exact (Nat.size_le_size (notation_bound g h0 h1 b x)).trans (hd L x hx)

theorem term_size_bound : {n : Nat} → (t : Term n) → SizeBound (evalTerm t)
  | _, .var j => ⟨1,fun L x hx=>by
    change (x j).size≤_
    rw [pow_one]
    exact (hx j).trans (by omega)⟩
  | _, .app f ts => sizeBound_comp (evalCode f) (fun j=>evalTerm (ts j))
      (code_size_bound f) (fun j=>term_size_bound (ts j))
end

/-- The canonical bits of malformed/noncanonical numerical payloads are
no longer than the original payload. -/
theorem decode_trim (w : BitString) : decodeBits (trim w) = decodeBits w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases he:trim w with
    | nil =>
      rw [he] at ih
      cases b <;> simp [trim,he,decodeBits,←ih]
    | cons c tail => simp [trim,he,decodeBits,←ih,he]

theorem decode_bits_trim (w : BitString) : (decodeBits w).bits=trim w := by
  rw [←decode_trim w]
  exact decode_canon_bits _ (trim_canon _)

theorem decode_size_le (w : BitString) : (decodeBits w).size≤w.length := by
  rw [←Nat.size_eq_bits_len,decode_bits_trim]
  exact trim_length w

def polyPow : Nat → Polynomial
  | 0 => [1]
  | d+1 => Polynomial.mul [2,1] (polyPow d)

theorem polyPow_eval (d L : Nat) : Polynomial.eval (polyPow d) L = (L+2)^d := by
  induction d with
  | zero => simp [polyPow,Polynomial.eval]
  | succ d ih =>
    rw [polyPow,Polynomial.eval_mul,ih,pow_succ]
    simp [Polynomial.eval]
    ring

#print axioms code_size_bound
#print axioms term_size_bound
#print axioms decode_bits_trim
#print axioms decode_size_le
#print axioms polyPow_eval
end
end ATG.PaperII.FormedBound2434
