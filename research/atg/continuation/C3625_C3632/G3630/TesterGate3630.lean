import ZeroTest3630
namespace G3630
open G3510 ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVNamedPower ATG.BinaryPVSharpSearch1071
noncomputable section
set_option maxHeartbeats 3000000

def iffForm {n:Nat}(p q:Form n):Form n:=.and (.imp p q) (.imp q p)

-- Two-way proof-level tests, for arbitrary actual formed arguments.
theorem not_one_iff_zero3630 {n:Nat}(a:Term n):
    Derives [] (iffForm (.eq (notT a) one) (.eq a z)):=by
  apply Derives.andI
  · apply Derives.impI
    apply Derives.dne
    apply Derives.notI
    let Γ:List (Form n):=[.not (.eq a z),.eq (notT a) one]
    have hn:Derives Γ (.not (.eq a z)):=Derives.hyp (by simp [Γ])
    have h1:Derives Γ (.eq (notT a) one):=Derives.hyp (by simp [Γ])
    have h0:=Derives.impE (bareWeak (not_at_nonzero3630 a)) hn
    exact Derives.notE (bareWeak (oneNeZero n)) (eqTrans (eqSym h1) h0)
  · exact not_at_zero3630 a

theorem nz_one_iff_nonzero3630 {n:Nat}(a:Term n):
    Derives [] (iffForm (.eq (nzT a) one) (.not (.eq a z))):=by
  apply Derives.andI
  · apply Derives.impI
    apply Derives.notI
    let Γ:List (Form n):=[.eq a z,.eq (nzT a) one]
    have hz:Derives Γ (.eq a z):=Derives.hyp (by simp [Γ])
    have h1:Derives Γ (.eq (nzT a) one):=Derives.hyp (by simp [Γ])
    have h0:=Derives.impE (bareWeak (nz_at_zero3630 a)) hz
    exact Derives.notE (bareWeak (oneNeZero n)) (eqTrans (eqSym h1) h0)
  · exact nz_at_nonzero3630 a

-- Actual intrinsic Sharp compiler clauses, not semantic aliases. They
-- expose the real sentinel used by the sharp quantifier search. The
-- proof of selectRaw's witness specification in bare PV is separate.
theorem sharp_not_gate3630 {n:Nat}(p:Sharp n):
    Derives [] (iffForm (embedOpen (OTest (.not p))) (.eq (sharpTest p) z)):=
  not_one_iff_zero3630 (sharpTest p)

theorem sharp_some_gate3630 {n:Nat}(t:Term n)(p:Sharp (n+1)):
    Derives [] (iffForm (embedOpen (OTest (.someLen t p)))
      (.not (.eq (searchTerm (.compose (sharpTest p)) (inclusiveClock t)) z))):=
  nz_one_iff_nonzero3630 _

theorem sharp_all_gate3630 {n:Nat}(t:Term n)(p:Sharp (n+1)):
    Derives [] (iffForm (embedOpen (OTest (.allLen t p)))
      (.eq (searchTerm (.compose (notT (sharpTest p))) (inclusiveClock t)) z)):=
  not_one_iff_zero3630 _

-- Boolean case test needed to turn an actual compiled NOT into the
-- logical complement of p=1. No promise of Boolean-valued p is hidden.
theorem not_gate_boolean3630 {n:Nat}(a:Term n):
    Derives [] (.imp (.or (.eq a z) (.eq a one))
      (iffForm (.eq (notT a) one) (.not (.eq a one)))):=by
  apply Derives.impI
  apply Derives.andI
  · apply Derives.impI
    apply Derives.notI
    let Γ:List (Form n):=[.eq a one,.eq (notT a) one,.or (.eq a z) (.eq a one)]
    have h1:Derives Γ (.eq a one):=Derives.hyp (by simp [Γ])
    have hn:Derives Γ (.eq (notT a) one):=Derives.hyp (by simp [Γ])
    have h0:=Derives.impE (bareWeak (Derives.andL (not_one_iff_zero3630 a))) hn
    exact Derives.notE (bareWeak (oneNeZero n)) (eqTrans (eqSym h1) h0)
  · apply Derives.impI
    let Γ:List (Form n):=[.not (.eq a one),.or (.eq a z) (.eq a one)]
    have hb:Derives Γ (.or (.eq a z) (.eq a one)):=Derives.hyp (by simp [Γ])
    have hn:Derives Γ (.not (.eq a one)):=Derives.hyp (by simp [Γ])
    apply Derives.orE hb
    · exact Derives.impE (bareWeak (not_at_zero3630 a)) (Derives.hyp (by simp))
    · exact Derives.falseE (Derives.notE (weakCons _ hn) (Derives.hyp (by simp)))

#print axioms not_one_iff_zero3630
#print axioms nz_one_iff_nonzero3630
#print axioms sharp_not_gate3630
#print axioms sharp_some_gate3630
#print axioms sharp_all_gate3630
#print axioms not_gate_boolean3630
end
end G3630
