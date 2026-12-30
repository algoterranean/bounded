import LiteralLaws
namespace D2610
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open D2602 D2554.Literal

noncomputable section

-- Actual literal proof in the historical calculus, no model premise:
-- a universally instantiated primitive basic12 order axiom.
theorem bare_baseBound : Derives ([]:List (Form 2)) baseBoundF :=by
  have h : Derives ([]:List (Form 2)) (.le z (.var 0)) :=
    .ax (.base (.le z (.var 0)) (by simp [basic12,x]))
  let σ:Sub 2 2:=![qt (.var 0) (.var 1),z]
  have hh:=Derives.sub σ h
  have he:subst σ (.le z (.var 0):Form 2)=baseBoundF:=by
    change Form.le (substTerm σ z) (σ 0)=_
    have hz:substTerm σ (z:Term 2)=z:=by
      change Term.app Code.zero _=Term.app Code.zero _
      congr 1;funext j;exact Fin.elim0 j
    rw [hz]
    rfl
  simpa only [List.map_nil,he] using hh

-- Exact base arithmetic consequences in arbitrary models satisfying
-- the ACTUAL primitive order axioms and length axioms, no truth extension.
def BasicModel (M:Structure):Prop:=
    ∀ p∈basic12,∀ e:Env M 2,Holds M e (embedOpen p)

theorem basic_zero_le (M:Structure)(H:BasicModel M)(a:M.Carrier):
  M.le (zeroVal M) a:=by
  have h:=H (.le z (.var 0)) (by simp [basic12,x]) ![a,a]
  change M.le (value M z (![a,a]:Env M 2)) a at h
  rw [zero_value] at h;exact h

theorem basic_succ_split (M:Structure)(H:BasicModel M)(x y:M.Carrier):
  M.le (sucM M y) x ↔ M.le y x ∧ y≠x:=by
  have h:=H (iffF (.le (succ (.var 1)) (.var 0))
    (.and (.le (.var 1) (.var 0)) (.not (.eq (.var 1) (.var 0)))))
    (by simp [basic12,ATG.BinaryPVBaseAxioms.x,ATG.BinaryPVBaseAxioms.y]) ![x,y]
  change (M.le (value M (succ (.var 1)) (![x,y]:Env M 2)) x→M.le y x ∧ y≠x) ∧
    (M.le y x ∧ y≠x→M.le (value M (succ (.var 1)) (![x,y]:Env M 2)) x) at h
  rw [suc_value] at h
  exact ⟨h.1,h.2⟩

theorem basic_succ_nonzero (M:Structure)(H:BasicModel M)(x:M.Carrier):
  sucM M x≠zeroVal M:=by
  intro hh
  have h:=basic_zero_le M H x
  rw [←hh] at h
  exact ((basic_succ_split M H x x).mp h).2 rfl

theorem basic_size_half (M:Structure)(H:BasicModel M)(x:M.Carrier)
    (hx:x≠zeroVal M):lenM M x=sucM M (lenM M (halfM M x)):=by
  have h:=H (.imp (.not (.eq (.var 0) z))
    (.eq (len (.var 0)) (succ (len (ms (.var 0) one)))))
      (by simp [basic12,ATG.BinaryPVBaseAxioms.x]) ![x,x]
  change (x≠value M z (![x,x]:Env M 2)→
    value M (len (.var 0)) (![x,x]:Env M 2)=
      value M (succ (len (ms (.var 0) one))) (![x,x]:Env M 2)) at h
  rw [zero_value,suc_value,len_value,len_value,half_value'] at h
  exact h hx

/-- Two precise order obligations suffice for the base-empty and
    index-split laws together with the already verified literal
    primitive axioms. These are explicit arithmetic goals, not a
    premise asserting the entire radix append conclusion. -/
structure OrderBridge (M:Structure):Prop where
  zeroUnique : ∀ a:M.Carrier,M.le a (zeroVal M)→a=zeroVal M
  succCancel : ∀ a b:M.Carrier,M.le (sucM M a) (sucM M b)→M.le a b
  halfMonotone : ∀ a t:M.Carrier,M.le (lenM M a) (lenM M t)→M.le (lenM M (halfM M a)) (lenM M t)

theorem partial_radix_laws (M:Structure)(H:BasicModel M)(A:OrderBridge M):
    (∀ s x:M.Carrier,M.le (zeroVal M) (quotaM M s x)) ∧
    (∀ j:M.Carrier,¬M.le (sucM M j) (lenM M (zeroVal M))) ∧
    (∀ x t:M.Carrier,M.le (lenM M x) (lenM M t)→M.le (lenM M (halfM M x)) (lenM M t)) ∧
    (∀ x j:M.Carrier,x≠zeroVal M → M.le (sucM M j) (lenM M x) →
      M.le (sucM M j) (lenM M (halfM M x)) ∨ j=lenM M (halfM M x)):=by
  refine ⟨fun s x=>basic_zero_le M H _,?_,A.halfMonotone,?_⟩
  · intro j hj
    have h0:=H (.eq (len z) z) (by simp [basic12]) ![j,j]
    change value M (len z) (![j,j]:Env M 2)=value M z (![j,j]:Env M 2) at h0
    rw [len_value,zero_value] at h0
    rw [h0] at hj
    exact basic_succ_nonzero M H j (A.zeroUnique _ hj)
  · intro x j hx hj
    rw [basic_size_half M H x hx] at hj
    have hj':M.le j (lenM M (halfM M x)):=A.succCancel _ _ hj
    by_cases he:j=lenM M (halfM M x)
    · exact Or.inr he
    · exact Or.inl ((basic_succ_split M H _ _).mpr ⟨hj',he⟩)

/-- No separate half monotonicity law is needed at a nonzero successor:
    the base size-halving identity and successor-order split already
    imply the precise guarded predecessor bound used by PIND. -/
theorem basic_halfGuard_nonzero (M:Structure)(H:BasicModel M)
    (x t:M.Carrier)(hx:x≠zeroVal M)(hg:M.le (lenM M x) (lenM M t)):
    M.le (lenM M (halfM M x)) (lenM M t):=by
  rw [basic_size_half M H x hx] at hg
  exact ((basic_succ_split M H _ _).mp hg).1

#print axioms basic_halfGuard_nonzero
#print axioms bare_baseBound
#print axioms basic_succ_split
#print axioms basic_succ_nonzero
#print axioms basic_size_half
#print axioms partial_radix_laws
end
end D2610
