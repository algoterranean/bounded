/-!
L1035 conditional abstract represented-word conflict family.
The actual native Cook–Levin encoding, literal length bounds, fixed
negative checker and U compatibility are mathematical premises here.
This file does not formalize their existence or the blacklist machine.
-/
namespace ConflictFamily

universe u v w
variable {F : Type u} {W : Type v} {C : Type w}

structure Conflict (V : F → W → Prop) (R : F → C → Prop) where
  key : F
  word : W
  cert : C
  validWord : V key word
  validCert : R key cert

structure BoundedConflict (V : F → W → Prop) (R : F → C → Prop)
    (lf : F → Nat) (lw : W → Nat) (lc : C → Nat) (n : Nat) where
  conflict : Conflict V R
  fBound : lf conflict.key ≤ n
  wBound : lw conflict.word ≤ n
  cBound : lc conflict.cert ≤ n

variable {V : F → W → Prop} {R : F → C → Prop}
variable {lf : F → Nat} {lw : W → Nat} {lc : C → Nat}

/-- Genuine compatibility excludes every represented bounded conflict. -/
theorem none_bounded
    (compatible : ∀ f w c, V f w → R f c → False) (n : Nat) :
    BoundedConflict V R lf lw lc n → False := by
  intro b
  exact compatible b.conflict.key b.conflict.word b.conflict.cert
    b.conflict.validWord b.conflict.validCert

/-- Increase the literal bound without changing any actual witness data. -/
def enlarge {m n : Nat} (h : m ≤ n) :
    BoundedConflict V R lf lw lc m → BoundedConflict V R lf lw lc n :=
  fun b => ⟨b.conflict, Nat.le_trans b.fBound h, Nat.le_trans b.wBound h,
    Nat.le_trans b.cBound h⟩

/-- A represented negative certificate and genuine length bounds turn
    every genuine F witness into an actual bounded conflict witness. -/
def pack {n : Nat} (f : F) (c : C) (rc : R f c)
    (fb : lf f ≤ n) (cb : lc c ≤ n)
    (wb : ∀ w, V f w → lw w ≤ n) :
    {w : W // V f w} → BoundedConflict V R lf lw lc n :=
  fun w => ⟨⟨f, w.val, c, w.property, rc⟩, fb, wb w.val w.property, cb⟩

/-- Abstract eventual stability of a descending cofinal negative family
    gives a least negative; no computable selection of drops assumed. -/
theorem stable_tail_least {D : Type} {le : D → D → Prop} {neg : D → Prop}
    (seq : Nat → D) (allNeg : ∀ k, neg (seq k))
    (cofinal : ∀ F, neg F → ∃ k, le (seq k) F)
    (descending : ∀ {i j}, i ≤ j → le (seq j) (seq i))
    (trans : ∀ {a b c}, le a b → le b c → le a c)
    (N : Nat) (stable : ∀ k, N ≤ k → le (seq N) (seq k)) :
    neg (seq N) ∧ ∀ F, neg F → le (seq N) F := by
  refine ⟨allNeg N, ?_⟩
  intro F hn
  obtain ⟨k, hk⟩ := cofinal F hn
  by_cases h : N ≤ k
  · exact trans (stable k h) hk
  · exact trans (descending (Nat.le_of_lt (Nat.lt_of_not_ge h))) hk

#print axioms none_bounded
#print axioms enlarge
#print axioms pack
#print axioms stable_tail_least

end ConflictFamily
