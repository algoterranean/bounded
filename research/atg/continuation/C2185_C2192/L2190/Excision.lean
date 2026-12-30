import L2174Source
namespace L2190
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof L2174

-- One source clause: a solved-class branch is paid locally; elsewhere
-- use actual residual response transport. No semantic axiom rule.
theorem guarded_payment {n : Nat} {Γ : List (Form n)} (B Qold Qnew : Form n)
    (hd : Derives Γ (.imp B Qold))
    (ht : Derives Γ (.imp (.not B) (.imp Qnew Qold))) :
    Derives Γ (.imp (.imp (.not B) Qnew) Qold) := by
  apply Derives.impI
  let Δ := (.imp (.not B) Qnew)::Γ
  have hp : Derives Δ (.imp (.not B) Qnew) := Derives.hyp (by simp [Δ])
  have hdb : Derives (B::Δ) (.imp B Qold) := Derives.weak
    (by intro p h; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hd
  have y : Derives (B::Δ) Qold := Derives.impE hdb (Derives.hyp (by simp))
  have htb : Derives ((.not B)::Δ) (.imp (.not B) (.imp Qnew Qold)) :=
    Derives.weak (by intro p h; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) ht
  have hn : Derives ((.not B)::Δ) (.not B) := Derives.hyp (by simp)
  have hp' : Derives ((.not B)::Δ) (.imp (.not B) Qnew) :=
    Derives.weak (by intro p h; exact List.mem_cons_of_mem _ h) hp
  have z : Derives ((.not B)::Δ) Qold := Derives.impE (Derives.impE htb hn) (Derives.impE hp' hn)
  have em : Derives Δ (.or B (.not B)) := by
    apply Derives.dne
    apply Derives.notI
    have hnot : Derives ((.not (.or B (.not B)))::Δ) (.not (.or B (.not B))) :=
      Derives.hyp (by simp)
    have nb : Derives ((.not (.or B (.not B)))::Δ) (.not B) := by
      apply Derives.notI
      have hb : Derives (B::(.not (.or B (.not B)))::Δ) B := Derives.hyp (by simp)
      have hna : Derives (B::(.not (.or B (.not B)))::Δ) (.not (.or B (.not B))) :=
        Derives.hyp (by simp)
      exact Derives.notE hna (Derives.orL hb)
    exact Derives.notE hnot (Derives.orR nb)
  exact Derives.orE em y z

-- Full source contraction after the actual chronological reply substitution.
-- For each old conjunct either supply its actual direct Q proof or a
-- guarded residual Q implication; the old winning proof is retained.
theorem mixed_refutation {n m : Nat} {Γ : List (Form n)} (s : Sub n m)
    (old : List (Form n)) (residual : List (Form m))
    (h : Derives Γ (.not (chain old)))
    (lift : ∀ p ∈ old,
      Derives (Γ.map (subst s)) (subst s p) ∨
      ∃ B Qnew : Form m,
       (.imp (.not B) Qnew) ∈ residual ∧
       Derives (Γ.map (subst s)) (.imp B (subst s p)) ∧
       Derives (Γ.map (subst s)) (.imp (.not B) (.imp Qnew (subst s p)))) :
    Derives (Γ.map (subst s)) (.not (chain residual)) := by
  apply proof_transport s old residual h
  intro p hp
  rcases lift p hp with hd | ⟨B,Qnew,hm,hd,ht⟩
  · exact Derives.weak (by intro a ha; exact List.mem_cons_of_mem _ ha) hd
  · exact member_transport residual (.imp (.not B) Qnew) (subst s p) hm
       (guarded_payment B (subst s p) Qnew hd ht)

-- Elementary paid bound for trie scan+rewind prefix. x = n+2,
-- P = (n+2)^d, d≥1. Two new exponent increments suffice.
theorem paid_prefix (x P T A : Nat) (hx : 2 ≤ x) (hp : x ≤ P)
    (ht : T ≤ P) (ha : A ≤ 2*x) : T+A ≤ P*x*x := by
  have h0 : T+A ≤ 3*P := by omega
  have h1 : 2*P ≤ P*x := by
    rw [Nat.mul_comm 2 P]
    exact Nat.mul_le_mul_left P hx
  have h2 : (P*x)*2 ≤ (P*x)*x := Nat.mul_le_mul_left _ hx
  have h3 : 3*P ≤ (P*x)*2 := by omega
  exact Nat.le_trans h0 (Nat.le_trans h3 h2)

#print axioms guarded_payment
#print axioms mixed_refutation
#print axioms paid_prefix
end L2190
