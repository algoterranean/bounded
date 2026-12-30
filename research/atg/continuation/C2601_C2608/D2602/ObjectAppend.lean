import SourceChain
namespace D2602
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open D2554.Formed D2554.Literal
noncomputable section
set_option maxHeartbeats 3000000

-- Guarded strict PIND table, avoiding a hidden clipping axiom:
-- outside |x|≤|t| the body is vacuous and p=0 pays the existential.
def guardBody : Form 5:=
  .and (.le (.var 0) (qTerm (.var 2) (.var 4)))
    (.imp (.le (len (.var 1)) (len (.var 4)))
      (chainAt (.var 1) (.var 0) (.var 2) (.var 3)))
def guardTable : Form 4:=.some guardBody
def guardParent : Form 4:=
  subst (Fin.cases (ms (.var 0) one) (fun j=>.var j.succ)) guardTable
def guardPind : Form 3:=
  .imp (instanceOf guardTable z)
    (.imp (.all (.imp guardParent guardTable)) (.all guardTable))

theorem guardTable_sem (M:Structure)(x s raw t:M.Carrier):
  Holds M ![x,s,raw,t] guardTable ↔
    ∃ p:M.Carrier,M.le p (quotaM M s t) ∧
      (M.le (lenM M x) (lenM M t) → chain M raw s x p):=by
  change (∃ p:M.Carrier,Holds M (extend p (![x,s,raw,t]:Env M 4)) guardBody) ↔ _
  simp only [guardBody,Holds,quota_value,len_value,chainAt_sem]
  rfl

-- Every field is a statement about the actual literal arithmetic terms,
-- not an opaque relation or assumption of the final chain.
-- The standard-coordinate truth of the laws is checked separately.
structure RadixLaws (M:Structure) : Prop where
  baseBound : ∀ s x:M.Carrier,M.le (zeroVal M) (quotaM M s x)
  baseStrict : ∀ s:M.Carrier,M.le (sucM M (zeroVal M)) (quotaM M s (zeroVal M))
  baseEmpty : ∀ j:M.Carrier,¬M.le (sucM M j) (lenM M (zeroVal M))
  halfGuard : ∀ x t:M.Carrier,M.le (lenM M x) (lenM M t) →
    M.le (lenM M (halfM M x)) (lenM M t)
  splitIndex : ∀ x j:M.Carrier,x≠zeroVal M → M.le (sucM M j) (lenM M x) →
    M.le (sucM M j) (lenM M (halfM M x)) ∨ j=lenM M (halfM M x)
  rowBound : ∀ s x p r:M.Carrier,x≠zeroVal M →
    M.le (sucM M p) (quotaM M s (halfM M x)) →
    M.le (sucM M r) (quotaM M s (oneVal M)) →
    M.le (sucM M (appendM M s (halfM M x) p r)) (quotaM M s x)
  outerBound : ∀ s x t p r:M.Carrier,x≠zeroVal M →
    M.le (sucM M p) (quotaM M s (halfM M x)) →
    M.le (sucM M r) (quotaM M s (oneVal M)) →
    M.le (lenM M x) (lenM M t) →
    M.le (appendM M s (halfM M x) p r) (quotaM M s t)
  oldRows : ∀ s x j p r:M.Carrier,x≠zeroVal M →
    M.le (sucM M j) (lenM M (halfM M x)) →
    priorM M s x j (appendM M s (halfM M x) p r)=priorM M s (halfM M x) j p ∧
    digitM M s x j (appendM M s (halfM M x) p r)=digitM M s (halfM M x) j p
  newRow : ∀ s x p r:M.Carrier,x≠zeroVal M →
    M.le (sucM M p) (quotaM M s (halfM M x)) →
    M.le (sucM M r) (quotaM M s (oneVal M)) →
    priorM M s x (lenM M (halfM M x)) (appendM M s (halfM M x) p r)=p ∧
    digitM M s x (lenM M (halfM M x)) (appendM M s (halfM M x) p r)=r

-- This proves preservation of ALL earlier checks in a model from
-- concrete term transport only, not an assumed global append law.
theorem actual_chain_append (M:Structure)(A:RadixLaws M)
    (raw s x p r:M.Carrier)(hx:x≠zeroVal M)
    (old:chain M raw s (halfM M x) p)
    (hr:M.le (sucM M r) (quotaM M s (oneVal M)))
    (ok:acceptM M raw s (lenM M (halfM M x)) p r):
    chain M raw s x (appendM M s (halfM M x) p r):=by
  refine ⟨A.rowBound s x p r hx old.1 hr,?_⟩
  intro j hj
  rcases A.splitIndex x j hx hj with h|h
  · obtain ⟨hp,hd⟩:=A.oldRows s x j p r hx h
    unfold acceptM at *
    rw [hp,hd]
    exact old.2 j h
  · subst j
    obtain ⟨hp,hd⟩:=A.newRow s x p r hx old.1 hr
    unfold acceptM at *
    rw [hp,hd]
    exact ok

theorem actual_chain_base (M:Structure)(A:RadixLaws M)(raw s:M.Carrier):
  chain M raw s (zeroVal M) (zeroVal M):=by
  refine ⟨A.baseStrict s,?_⟩
  intro j hj
  exact False.elim (A.baseEmpty j hj)

-- Remaining source-specific producer: a checked row in this exact
-- source-bound format (including init at index zero) is available
-- for each valid prefix below the given paid target. No independent
-- guessed initial row or all future rows existentially assumed.
def LocalSource (M:Structure)(raw s t:M.Carrier):Prop:=
  ∀ x p:M.Carrier,x≠zeroVal M → M.le (lenM M x) (lenM M t) →
    chain M raw s (halfM M x) p →
    ∃ r:M.Carrier,M.le (sucM M r) (quotaM M s (oneVal M)) ∧
      acceptM M raw s (lenM M (halfM M x)) p r

theorem guarded_step (M:Structure)(A:RadixLaws M)(raw s t:M.Carrier)
    (H:LocalSource M raw s t)(x:M.Carrier)
    (hh:Holds M ![halfM M x,s,raw,t] guardTable):
    Holds M ![x,s,raw,t] guardTable:=by
  apply (guardTable_sem M x s raw t).mpr
  by_cases hx:x=zeroVal M
  · subst x
    exact ⟨zeroVal M,A.baseBound s t,fun _=>actual_chain_base M A raw s⟩
  · by_cases hg:M.le (lenM M x) (lenM M t)
    · obtain ⟨p,_,hp⟩:=(guardTable_sem M _ _ _ _).mp hh
      have old:=hp (A.halfGuard x t hg)
      obtain ⟨r,hr,ok⟩:=H x p hx hg old
      exact ⟨_,A.outerBound s x t p r hx old.1 hr hg,fun _=>actual_chain_append M A raw s x p r hx old hr ok⟩
    · exact ⟨zeroVal M,A.baseBound s t,fun h=>False.elim (hg h)⟩

#print axioms guardTable_sem
#print axioms actual_chain_append
#print axioms guarded_step
end
end D2602
