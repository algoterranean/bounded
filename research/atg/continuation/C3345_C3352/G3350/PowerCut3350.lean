import Std
namespace G3350

-- Mathematical specification of the economical binary exponent
-- comparator already implemented/proved by saturation in G3325.
def cap (b k t:Nat):Nat := min t (b^k)

theorem capBelow (b k t:Nat):cap b k t<t↔b^k<t:=by
  unfold cap
  by_cases h:b^k<t
  · rw [Nat.min_eq_right (Nat.le_of_lt h)]
  · rw [Nat.min_eq_left (Nat.le_of_not_gt h)]
    omega

theorem capExactBelow (b k t:Nat)(h:cap b k t<t):cap b k t=b^k:=
  Nat.min_eq_right (Nat.le_of_lt ((capBelow b k t).mp h))

-- A true positive receipt not timely at k pays the entire k power of
-- every smaller represented base. No exponentiation-totality premise.
theorem oneReceiptPay (B b k t:Nat)(hb:B≤b)(h:cap b k t<t):
    cap B k t=B^k ∧ cap B k t<t:=by
  have hlt: B^k<t:=Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hb k) ((capBelow b k t).mp h)
  exact ⟨Nat.min_eq_right (Nat.le_of_lt hlt),(capBelow B k t).mpr hlt⟩

-- Composition of two genuine long positive receipts. Their elapsed
-- numbers supply a *represented* second cutoff, not a hypothetical power.
theorem twoReceiptsPay (B b c k l d t u:Nat)
    (hB:0<B)(hb:B≤b)(hc:t≤c)(h₁:cap b k t<t)(h₂:cap c l u<u)
    (hd:d≤k*l):
    cap B d u=B^d ∧ cap B d u<u:=by
  have hB1:B^k≤t:=Nat.le_of_lt ((oneReceiptPay B b k t hb h₁).2 |> (capBelow B k t).mp)
  have hPow:(B^k)^l≤c^l:=Nat.pow_le_pow_left (Nat.le_trans hB1 hc) l
  have hD:B^d≤(B^k)^l:=by
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right hB hd
  have hh:B^d<u:=Nat.lt_of_le_of_lt (Nat.le_trans hD hPow) ((capBelow c l u).mp h₂)
  exact ⟨Nat.min_eq_right (Nat.le_of_lt hh),(capBelow B d u).mpr hh⟩

-- Physical length representation is modeled by L; a returned exact
-- cap is physically constructible by taking a prefix of the long
-- receipt. The external actual-model argument uses the same true
-- universal FP operations on historical words/records.
def TotalPow (L:Nat→Prop)(k:Nat):Prop :=
  ∀B,2≤B→L B→L (B^k)

theorem receiptTotalPow (L:Nat→Prop)(k:Nat)
    (down:∀a b,L b→a≤b→L a)
    (pay:∀B,2≤B→L B→∃b t,B≤b∧L t∧cap b k t<t):
    TotalPow L k:=by
  intro B hB hL
  obtain ⟨b,t,hb,ht,hcap⟩:=pay B hB hL
  obtain ⟨he,hl⟩:=oneReceiptPay B b k t hb hcap
  exact down _ _ ht (Nat.le_of_lt (he ▸ hl))

theorem totalPowDown (L:Nat→Prop)(k d:Nat)
    (down:∀a b,L b→a≤b→L a)(hk:TotalPow L k)(hd:d≤k):
    TotalPow L d:=by
  intro B hB hL
  exact down _ _ (hk B hB hL) (Nat.pow_le_pow_right (by omega) hd)

theorem totalPowMul (L:Nat→Prop)(k d:Nat)
    (one:∀B,2≤B→L B→L 1)(hk:TotalPow L k)(hd:TotalPow L d):
    TotalPow L (k*d):=by
  intro B hB hL
  rw [Nat.pow_mul]
  by_cases h:k=0
  · subst k;simp
    exact one B hB hL
  · have h1:2≤B^k:=Nat.le_trans hB (Nat.le_pow (by omega))
    exact hd _ h1 (hk B hB hL)

theorem totalPowAdd (L:Nat→Prop)(k d:Nat)
    (mul:∀a b,L a→L b→L (a*b))(hk:TotalPow L k)(hd:TotalPow L d):
    TotalPow L (k+d):=by
  intro B hB hL
  rw [Nat.pow_add]
  exact mul _ _ (hk B hB hL) (hd B hB hL)

theorem totalPowOne (L:Nat→Prop):TotalPow L 1:=by
  intro B _ hL
  simpa using hL

-- Exact abstract cut characterization under the external native
-- compiler transfer. Proof/model compiler obligations are explicit.
theorem exactBoundary (L:Nat→Prop)(Good Bad:Nat→Prop)(D:Prop)
    (partition:∀d,Bad d↔¬Good d)
    (receiptPay:∀k,Bad k→TotalPow L k)
    (compiler:∀d,Good d→TotalPow L d→D)(hD:¬D)(k:Nat):
    Bad k↔TotalPow L k:=by
  constructor
  · exact receiptPay k
  · intro h
    apply (partition k).mpr
    intro hg
    exact hD (compiler k hg h)

theorem badProduct (L:Nat→Prop)(Good Bad:Nat→Prop)(D:Prop)
    (partition:∀d,Bad d↔¬Good d)
    (receiptPay:∀k,Bad k→TotalPow L k)
    (compiler:∀d,Good d→TotalPow L d→D)(hD:¬D)
    (one:∀B,2≤B→L B→L 1)(k l:Nat)(hk:Bad k)(hl:Bad l):
    Bad (k*l):=
  (exactBoundary L Good Bad D partition receiptPay compiler hD _).mpr
    (totalPowMul L k l one (receiptPay k hk) (receiptPay l hl))

theorem noProductGap (L:Nat→Prop)(Good Bad:Nat→Prop)(D:Prop)
    (receiptPay:∀k,Bad k→TotalPow L k)
    (compiler:∀d,Good d→TotalPow L d→D)(hD:¬D)
    (one:∀B,2≤B→L B→L 1)(down:∀a b,L b→a≤b→L a)
    (k l d:Nat)(hk:Bad k)(hl:Bad l)(hg:Good d):
    k*l<d:=by
  apply Nat.lt_of_not_ge
  intro h
  have hp:=totalPowMul L k l one (receiptPay k hk) (receiptPay l hl)
  exact hD (compiler d hg (totalPowDown L _ _ down hp h))

-- Literal standard-open representation of an exact power paid by a
-- physical word of length T. Evaluate cap only up to T+1.
def Paid (B d T:Nat):Prop := cap B d (T+1)=T

theorem paidExact (B d T:Nat):Paid B d T↔B^d=T:=by
  unfold Paid cap
  constructor
  · intro h
    by_cases hh:B^d≤T
    · rwa [Nat.min_eq_right (by omega : B^d≤T+1)] at h
    · rw [Nat.min_eq_left (by omega : T+1≤B^d)] at h
      omega
  · intro h
    rw [h,Nat.min_eq_right (by omega : T≤T+1)]

theorem paidFromLong (B b d t:Nat)(hb:B≤b)(h:cap b d t<t):
    ∃T,T<t∧Paid B d T:=by
  have hh:=oneReceiptPay B b d t hb h
  exact ⟨cap B d t,hh.2,(paidExact B d _).mpr hh.1.symm⟩

theorem paidCompose (B k d T U:Nat)(hT:Paid B k T)(hU:Paid T d U):
    Paid B (k*d) U:=by
  rw [paidExact,Nat.pow_mul,(paidExact B k T).mp hT]
  exact (paidExact T d U).mp hU

theorem paidAdd (B k d T U:Nat)(hT:Paid B k T)(hU:Paid B d U):
    Paid B (k+d) (T*U):=by
  rw [paidExact,Nat.pow_add,(paidExact B k T).mp hT,(paidExact B d U).mp hU]

theorem paidDown (B k d T:Nat)(hB:0<B)(hT:Paid B k T)(hd:d≤k):
    ∃S,S≤T∧Paid B d S:=by
  refine ⟨B^d,?_ ,(paidExact B d _).mpr rfl⟩
  rw [←(paidExact B k T).mp hT]
  exact Nat.pow_le_pow_right hB hd

-- The exponent itself has physical payment when base ≥2.
theorem exponentPaid (B k T:Nat)(hB:2≤B)(hT:Paid B k T):k≤T:=by
  have h:∀j:Nat,j≤2^j:=by
    intro j
    induction j with
    | zero=>decide
    | succ j ih=>
      rw [Nat.pow_succ]
      have hp:=Nat.two_pow_pos j
      omega
  rw [←(paidExact B k T).mp hT]
  exact Nat.le_trans (h k) (Nat.pow_le_pow_left hB k)

#print axioms capBelow
#print axioms capExactBelow
#print axioms oneReceiptPay
#print axioms twoReceiptsPay
#print axioms receiptTotalPow
#print axioms totalPowDown
#print axioms totalPowMul
#print axioms totalPowAdd
#print axioms totalPowOne
#print axioms exactBoundary
#print axioms badProduct
#print axioms noProductGap
#print axioms paidExact
#print axioms paidFromLong
#print axioms paidCompose
#print axioms paidAdd
#print axioms paidDown
#print axioms exponentPaid
end G3350
