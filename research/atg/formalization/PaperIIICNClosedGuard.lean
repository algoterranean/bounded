import PaperIIICNBareNative

namespace ATGPaperIIICNClosedGuard
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBareLaws ATGPaperIIICNBarePadding ATGPaperIIICNBareNative ATGPaperIIINativeOnly

theorem bracket_unique (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (y h k : M.Num) (H : Bracket M cnExp s y h) (K : Bracket M cnExp s y k) : h=k := by
  let F := basic_facts M HV s
  obtain ⟨Z,Hz⟩ := bracket_build F HV s cnExp (cn_graphLaws M HV s) y h H
  obtain ⟨W,Hw⟩ := bracket_build F HV s cnExp (cn_graphLaws M HV s) y k K
  exact bitlength_unique F HV s y h k Z W Hz Hw

theorem bracket_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (y h : M.Num) (H : Bracket M cnExp s y h) : M.le h (suc M y) := by
  obtain ⟨k,hk,K⟩ := bracket_total (basic_facts M HV s) HV s cnExp (cn_graphLaws M HV s) y
  exact (bracket_unique M HV s y h k H K).symm ▸ hk

/-- Only free number slots r,x; bit-length graph arguments are explicitly
    existentially number-bounded by r+1,x+1. No string quantifiers. -/
def closedPureGuard (p d : Nat) : Formula :=
  .someLE (.add (.var 0) .one)
    (.someLE (.add (.var 2) .one)
      (subBound (fun i=>.var (if i=0 then 2 else if i=1 then 3 else if i=2 then 1 else 0))
        id (pureGuard cnExp p d)))

theorem closedPureGuard_eval (M : Model) (n : NEnv M) (s : SEnv M) (p d : Nat) :
    Eval M n s (closedPureGuard p d) ↔
    ∃ hr,M.le hr (suc M (n 0)) ∧ ∃ hx,M.le hx (suc M (n 1)) ∧
      Eval M (guardEnv (n 0) (n 1) hr hx) s (pureGuard cnExp p d) := by
  change (∃ hr,M.le hr (suc M (n 0)) ∧ ∃ hx,M.le hx (suc M (n 1)) ∧
      Eval M (push hx (push hr n)) s
      (subBound (fun i=>.var (if i=0 then 2 else if i=1 then 3 else if i=2 then 1 else 0))
        id (pureGuard cnExp p d))) ↔ _
  have hh (hr hx : M.Num) : subNEnv M (push hx (push hr n)) s
      (fun i=>.var (if i=0 then 2 else if i=1 then 3 else if i=2 then 1 else 0)) =
      guardEnv (n 0) (n 1) hr hx := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;>
      simp [subNEnv,evalTerm,push,guardEnv,h0,h1,h2]
  constructor
  · rintro ⟨hr,hrb,hx,hxb,h⟩
    rw [eval_subBound,hh] at h
    exact ⟨hr,hrb,hx,hxb,h⟩
  · rintro ⟨hr,hrb,hx,hxb,h⟩
    refine ⟨hr,hrb,hx,hxb,?_⟩
    rwa [eval_subBound,hh]

theorem pureGuard_rebase (M : Model) (n : NEnv M) (s : SEnv M) (p d : Nat) :
    Eval M n s (pureGuard cnExp p d) ↔
      Eval M (guardEnv (n 0) (n 1) (n 2) (n 3)) s (pureGuard cnExp p d) := by
  rw [pureGuard_model,pureGuard_model]
  rfl

theorem pureGuard_implies_closed (M : Model) (HV : Satisfies M V0.Axiom) (n : NEnv M)
    (s : SEnv M) (p d : Nat) (H : Eval M n s (pureGuard cnExp p d)) :
    Eval M n s (closedPureGuard p d) := by
  have hh := (pureGuard_model M n s p d).mp H
  refine (closedPureGuard_eval M n s p d).mpr
    ⟨n 2,bracket_bound M HV s _ _ hh.2.2.2.1,n 3,bracket_bound M HV s _ _ hh.2.2.2.2,?_⟩
  exact (pureGuard_rebase M n s p d).mp H

theorem modal_rebase (M : Model) (m : Nat) (n n' : NEnv M) (s : SEnv M)
    (he : n 0=n' 0) : Holds M n s (modal m) ↔ Holds M n' s (modal m) := by
  have h (Z : M.Str) : Eval M n (push Z s) (modAt m 1 0) ↔ Eval M n' (push Z s) (modAt m 1 0) := by
    rw [modAt_general,modAt_general]
    apply formula_local (modFormula m) (scoped_mod m)
    · intro i hi
      have h0:i=0 := by omega
      subst i; exact he
    · intro i hi; rfl
  constructor
  · rintro ⟨Z,hZ⟩
    exact ⟨Z,(h Z).mp hZ⟩
  · rintro ⟨Z,hZ⟩
    exact ⟨Z,(h Z).mpr hZ⟩

theorem nativeOnly_rebase (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat) (hm : 0<m)
    (n n' : NEnv M) (s : SEnv M) (he : n 0=n' 0) :
    Holds M n s (nativeOnly m) ↔ Holds M n' s (nativeOnly m) := by
  rw [nativeOnly_iff M HV m hm, nativeOnly_iff M HV m hm]
  exact modal_rebase M m n n' s he

/-- Exact bound-variable pure guard and one physical native scanner witness. -/
def closedNativeH (m p d : Nat) : FullFormula :=
  .implies (.bounded (closedPureGuard p d)) (nativeOnly m)

theorem closedNativeH_iff_pureNativeH (M : Model) (HV : Satisfies M V0.Axiom)
    (m p d : Nat) (hm : 0<m) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (closedNativeH m p d)) ↔
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureNativeH m p d)) := by
  constructor
  · intro h n s hg
    exact h n s (pureGuard_implies_closed M HV n s p d hg)
  · intro h n s hg
    obtain ⟨hr,hrb,hx,hxb,hg'⟩ := (closedPureGuard_eval M n s p d).mp hg
    have hw := h (guardEnv (n 0) (n 1) hr hx) s hg'
    exact (nativeOnly_rebase M HV m hm (guardEnv (n 0) (n 1) hr hx) n s rfl).mp hw

theorem closedNative_order (M : Model) (HV : Satisfies M V0.Axiom)
    (m p d q e : Nat) (hm : 0<m) (hd : 0<d) (hcross : p*e≤q*d) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (closedNativeH m q e)) →
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (closedNativeH m p d)) := by
  rw [closedNativeH_iff_pureNativeH M HV m q e hm,closedNativeH_iff_pureNativeH M HV m p d hm]
  exact pureNative_order M HV m p d q e hm hd hcross

theorem closedNative_product (M : Model) (HV : Satisfies M V0.Axiom)
    (m k p d : Nat) (hm : 0<m) (hk : 0<k) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (closedNativeH (m*k) p d)) ↔
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (closedNativeH m p d)) ∧
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (closedNativeH k p d)) := by
  rw [closedNativeH_iff_pureNativeH M HV _ p d (Nat.mul_pos hm hk),
      closedNativeH_iff_pureNativeH M HV m p d hm,closedNativeH_iff_pureNativeH M HV k p d hk]
  exact pureNative_product M HV m k p d hm hk

theorem closedNative_power (M : Model) (HV : Satisfies M V0.Axiom)
    (m e p d : Nat) (hm : 0<m) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (closedNativeH (m^(e+1)) p d)) ↔
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (closedNativeH m p d)) := by
  rw [closedNativeH_iff_pureNativeH M HV _ p d (Nat.pow_pos hm),
      closedNativeH_iff_pureNativeH M HV m p d hm]
  exact pureNative_power M HV m e p d hm

theorem closedGuard_padding (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) (L : M.Num) (D C p d : Nat)
    (HG : Eval M n s (closedPureGuard p d))
    (hrpos : strict M M.zero (n 0))
    (hL : M.le L (powM M (M.add (suc M (n 0)) (suc M (n 0))) D))
    (hDC : D≤C) (hconst : (2*D+1)^d≤C^p) :
    Eval M (pairEnv L (powM M (M.add (suc M (n 1)) (suc M (n 1))) C)) s (closedPureGuard p d) := by
  obtain ⟨hr,hrb,hx,hxb,hg⟩ := (closedPureGuard_eval M n s p d).mp HG
  obtain ⟨a,b,h⟩ := literal_host_padding (basic_facts M HV s) HV s _ _ _ _ L D C p d hg hrpos hL hDC hconst
  have hclosed := pureGuard_implies_closed M HV _ s p d h
  obtain ⟨r,hr',x,hx',hg'⟩ := (closedPureGuard_eval M _ s p d).mp hclosed
  exact (closedPureGuard_eval M _ s p d).mpr ⟨r,hr',x,hx',hg'⟩

end ATGPaperIIICNClosedGuard
#print axioms ATGPaperIIICNClosedGuard.bracket_unique
#print axioms ATGPaperIIICNClosedGuard.bracket_bound
#print axioms ATGPaperIIICNClosedGuard.closedPureGuard_eval
#print axioms ATGPaperIIICNClosedGuard.pureGuard_rebase
#print axioms ATGPaperIIICNClosedGuard.pureGuard_implies_closed
#print axioms ATGPaperIIICNClosedGuard.modal_rebase
#print axioms ATGPaperIIICNClosedGuard.nativeOnly_rebase
#print axioms ATGPaperIIICNClosedGuard.closedNativeH_iff_pureNativeH
#print axioms ATGPaperIIICNClosedGuard.closedNative_order
#print axioms ATGPaperIIICNClosedGuard.closedNative_product
#print axioms ATGPaperIIICNClosedGuard.closedNative_power
#print axioms ATGPaperIIICNClosedGuard.closedGuard_padding
