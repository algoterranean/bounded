import PaperIVSeries1081Independence

/-! Binary-index stationary certificate. Each input bit is consumed once;
two dense GF(2) matrix multiplications per bit, and two boundary-vector
multiplications, are checked by actual partial parity bits. No unary
numeric representative of the decoded magnitude is needed. -/
namespace ATG.PaperIVSeries1082
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1080.Candidate ATG.PaperIVSeries1081.Candidate
open ATG.TwoSorted PaperI.NativeFormula
noncomputable section
local instance (X : List Bool) (i : Nat) : Decidable (bitAt X i) := inferInstanceAs (Decidable (X.getD i false=true))
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def binPrefix (X : List Bool) : Nat→Nat
  | 0=>0
  | i+1=>2*binPrefix X i+(if bitAt X i then 1 else 0)

def sqArea (q : Nat) := q*q*(q+1)
def slot (q r a b k : Nat) := r*sqArea q+(a*q+b)*(q+1)+k
def pbit (W : List Bool) (q r a b k : Nat) := bitAt W (slot q r a b k)
def output (W : List Bool) (q r a b : Nat) := pbit W q r a b q
def A (W : List Bool) (q i a b : Nat) := output W q (3*i) a b
def Sq (W : List Bool) (q i a b : Nat) := output W q (3*i+1) a b
def BM (W : List Bool) (q i a b : Nat) := output W q (3*i+2) a b

def localMul (q r : Nat) (W : List Bool) (U V : Nat→Nat→Prop) :=
  ∀ a<q,∀ b<q,¬pbit W q r a b 0 ∧
    (∀ k<q,pbit W q r a b (k+1)↔Xor (pbit W q r a b k) (U a k∧V k b))

def binLocal (q l b : Nat) (E X W : List Bool) : Prop :=
  cvalid q E ∧ X.length=l+1 ∧ bitAt X l ∧
  W.length=(3*l+3)*sqArea q+1 ∧ bitAt W ((3*l+3)*sqArea q) ∧ b≤1 ∧
  (∀ a<q,∀ z<q,A W q 0 a z↔a=z) ∧
  (∀ i<l,
    localMul q (3*i+1) W (A W q i) (A W q i) ∧
    localMul q (3*i+2) W (Sq W q i) (bulk E q) ∧
    (∀ a<q,∀ z<q,A W q (i+1) a z↔
       ((bitAt X i ∧ BM W q i a z)∨(¬bitAt X i ∧ Sq W q i a z)))) ∧
  localMul q (3*l+1) W (fun a k=>a=0∧left E k) (A W q l) ∧
  localMul q (3*l+2) W (output W q (3*l+1)) (fun k z=>z=0∧right E q k) ∧
  (output W q (3*l+2) 0 0↔b=1)

def matrixOf (q : Nat) (P : Nat→Nat→Prop) : Matrix (Fin q) (Fin q) F₂ :=
  Matrix.of fun a b=>fieldBit (P a.val b.val)

theorem localMul_sound (q r : Nat) (W : List Bool) (U V : Nat→Nat→Prop)
    (h : localMul q r W U V) :
    matrixOf q (output W q r)=matrixOf q U*matrixOf q V := by
  ext a b
  have hh:=h a.val a.isLt b.val b.isLt
  change fieldBit (pbit W q r a.val b.val q)=_
  rw [parity_sum (pbit W q r a.val b.val) (U a.val) (fun k=>V k b.val)
    q hh.1 hh.2 q (le_refl _),Matrix.mul_apply]
  exact (Fin.sum_univ_eq_sum_range (fun k=>fieldBit (U a.val k)*fieldBit (V k b.val)) q).symm

theorem matrix_bulk_eq (q : Nat) (E : List Bool) :
    matrixOf q (bulk E q)=bulkMatrix q E := rfl

theorem bit_power_trace (q l b : Nat) (E X W : List Bool) (h : binLocal q l b E X W) :
    ∀ i≤l,matrixOf q (A W q i)=(bulkMatrix q E)^binPrefix X i := by
  obtain ⟨hv,hx,hxm,hw,hwm,hb,hi,hs,hL,hR,hout⟩:=h
  intro i hil
  induction i with
  | zero =>
    rw [binPrefix,pow_zero]
    ext a z
    change fieldBit (A W q 0 a.val z.val) = _
    rw [fieldBit_iff (hi a.val a.isLt z.val z.isLt),Matrix.one_apply]
    by_cases he:a=z
    · subst z; simp [fieldBit]
    · have hn:a.val≠z.val:=fun hh=>he (Fin.ext hh)
      simp [fieldBit,he,hn]
  | succ i ih =>
    obtain ⟨h1,h2,h3⟩:=hs i (by omega)
    have hsq : matrixOf q (Sq W q i)=(bulkMatrix q E)^binPrefix X i*(bulkMatrix q E)^binPrefix X i := by
      rw [←ih (by omega)]
      exact localMul_sound _ _ _ _ _ h1
    have hbm : matrixOf q (BM W q i)=matrixOf q (Sq W q i)*bulkMatrix q E :=
      localMul_sound _ _ _ _ _ h2
    rw [binPrefix]
    by_cases hx:bitAt X i
    · have hh:matrixOf q (A W q (i+1))=matrixOf q (BM W q i) := by
        ext a z
        exact fieldBit_iff ((h3 a.val a.isLt z.val z.isLt).trans (by simp [hx]))
      rw [hh,hbm,hsq,←pow_add,←pow_succ,if_pos hx]
      congr 1;omega
    · have hh:matrixOf q (A W q (i+1))=matrixOf q (Sq W q i) := by
        ext a z
        exact fieldBit_iff ((h3 a.val a.isLt z.val z.isLt).trans (by simp [hx]))
      rw [hh,hsq,←pow_add,if_neg hx]
      congr 1;omega

theorem binary_candidate_sound (q l b : Nat) (E X W : List Bool) (h : binLocal q l b E X W) :
    stationary (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E) (binPrefix X l)=(b:F₂) := by
  have hp := bit_power_trace _ _ _ _ _ _ h l (le_refl _)
  obtain ⟨hv,hx,hxm,hw,hwm,hb,hi,hs,hL,hR,hout⟩:=h
  have hq:=hv.1
  let z : Fin q := ⟨0,hq⟩
  have hl := localMul_sound _ _ _ _ _ hL
  have hr := localMul_sound _ _ _ _ _ hR
  have hleft (j : Fin q) : (matrixOf q (fun a k=>a=0∧left E k)*matrixOf q (A W q l)) z j =
      (leftMatrix q E*(bulkMatrix q E)^binPrefix X l) 0 j := by
    rw [hp,Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    change fieldBit (0=0∧left E k.val)*_ = fieldBit (left E k.val)*_
    simp
  have hfinal := congrArg (fun M : Matrix (Fin q) (Fin q) F₂=>M z z) hr
  change fieldBit (output W q (3*l+2) 0 0)=_ at hfinal
  rw [hl] at hfinal
  dsimp only at hfinal
  rw [Matrix.mul_apply] at hfinal
  have he : (∑ j : Fin q,(matrixOf q (fun a k=>a=0∧left E k)*matrixOf q (A W q l)) z j *
      matrixOf q (fun k z=>z=0∧right E q k) j z)=
      stationary (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E) (binPrefix X l) := by
    unfold stationary
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [hleft j]
    congr 1
    change fieldBit (0=0∧right E q j.val)=fieldBit (right E q j.val)
    simp
  rw [he,fieldBit_iff hout] at hfinal
  have hb' : b=0∨b=1:=by omega
  rcases hb' with rfl|rfl <;> simpa [fieldBit] using hfinal.symm

end
end ATG.PaperIVSeries1082
