import PaperIIITrace
import Mathlib.Data.Nat.ModEq

/- Actual finite table CRT compiler, using Mathlib's proved natural CRT.
   This gives the concrete scan part of manuscript thm:powercrt;
   old-language V0 syntactic entailment still needs an internal formal bridge. -/
namespace ATGPaperIIITrace

open Nat
open scoped Nat

def crtPrefix {m n r : Nat} {xs : Fin r → Bool}
    (hm : 0<m) (hn : 0<n) (co : m.Coprime n)
    (P : Prefix m r xs) (Q : Prefix n r xs) : Prefix (m*n) r xs where
  row := fun j => ⟨(Nat.chineseRemainder co (P.row j).val (Q.row j).val).val,
    Nat.chineseRemainder_lt_mul co _ _ (Nat.ne_of_gt hm) (Nat.ne_of_gt hn)⟩
  init := by
    change (Nat.chineseRemainder co (P.row ⟨0,by omega⟩).val (Q.row ⟨0,by omega⟩).val).val = 0
    rw [P.init,Q.init]
    have h := Nat.chineseRemainder_modEq_unique co
      (a:=0) (b:=0) (z:=0) (Nat.ModEq.refl 0) (Nat.ModEq.refl 0)
    exact h.symm.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul co 0 0 (Nat.ne_of_gt hm) (Nat.ne_of_gt hn))
      (Nat.mul_pos hm hn)
  update := by
    intro i
    let a := (P.row i.castSucc).val
    let b := (Q.row i.castSucc).val
    let a' := (P.row i.succ).val
    let b' := (Q.row i.succ).val
    let w := (Nat.chineseRemainder co a b).val
    let w' := (Nat.chineseRemainder co a' b').val
    let d := bitNat (xs i)
    change w' = (w+d)%(m*n)
    have ha : a' ≡ a+d [MOD m] := by
      change (P.row i.succ).val ≡ (P.row i.castSucc).val+bitNat (xs i) [MOD m]
      rw [P.update]
      exact Nat.mod_modEq _ _
    have hb : b' ≡ b+d [MOD n] := by
      change (Q.row i.succ).val ≡ (Q.row i.castSucc).val+bitNat (xs i) [MOD n]
      rw [Q.update]
      exact Nat.mod_modEq _ _
    have hwa : w ≡ a [MOD m] := (Nat.chineseRemainder co a b).property.1
    have hwb : w ≡ b [MOD n] := (Nat.chineseRemainder co a b).property.2
    have hwa' : w' ≡ a' [MOD m] := (Nat.chineseRemainder co a' b').property.1
    have hwb' : w' ≡ b' [MOD n] := (Nat.chineseRemainder co a' b').property.2
    have h1 : w' ≡ w+d [MOD m] := hwa'.trans (ha.trans (hwa.add_right d).symm)
    have h2 : w' ≡ w+d [MOD n] := hwb'.trans (hb.trans (hwb.add_right d).symm)
    have h3 : w' ≡ w+d [MOD m*n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul co).1 ⟨h1,h2⟩
    have hlt : w' < m*n := Nat.chineseRemainder_lt_mul co a' b' (Nat.ne_of_gt hm) (Nat.ne_of_gt hn)
    exact (Nat.mod_eq_of_modEq h3.symm hlt).symm

theorem grant_crt {m n i j : Nat} (hm : 0<m) (hn : 0<n) (co : m.Coprime n)
    (H : Grant m i j) (K : Grant n i j) : Grant (m*n) i j := by
  intro x r hx hg xs
  obtain ⟨P⟩ := H x r hx hg xs
  obtain ⟨Q⟩ := K x r hx hg xs
  exact ⟨rawFromPrefix (crtPrefix hm hn co (prefixFromRaw P) (prefixFromRaw Q))⟩

theorem grant_crt_iff {m n i j : Nat} (hm : 0<m) (hn : 0<n) (co : m.Coprime n) :
    Grant (m*n) i j ↔ (Grant m i j ∧ Grant n i j) := by
  constructor
  · intro h
    exact ⟨grant_divisor hm (Nat.dvd_mul_right _ _) h,
      grant_divisor hn (Nat.dvd_mul_left _ _) h⟩
  · rintro ⟨h,k⟩
    exact grant_crt hm hn co h k

end ATGPaperIIITrace

#print axioms ATGPaperIIITrace.crtPrefix
#print axioms ATGPaperIIITrace.grant_crt
#print axioms ATGPaperIIITrace.grant_crt_iff
