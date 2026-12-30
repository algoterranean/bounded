namespace R2137
open ATG.BinaryPVFormation R2121

-- Search a public predicate, consuming one private paid notation bit per
-- candidate index. Positive result i+1, zero for no hit. All constructors
-- below are actual archived intrinsic Code.
def scanStep {p : Nat} (test : Code (p+1)) : Code (p+2) :=
  .compose (addT (.var 0)
    (mulT (.app test (Fin.cases (lenT (.var 1)) (fun j=>.var j.succ.succ)))
      (succT (lenT (.var 1)))))
def scan {p : Nat} (test : Code (p+1)) : Code (p+1) :=
  .notation (.compose C0) (scanStep test) (scanStep test) (.compose (lenT (.var 0)))

theorem sizeHalf (y : Nat) (hy : y≠0) : y.size=(y/2).size+1 := by
  by_cases h : y=1
  · subst y; decide
  have hp : y/2≠0 := by omega
  let k := (y/2).log2
  have hk : 2^k≤y/2 ∧ y/2<2^(k+1) := (Nat.log2_eq_iff hp).mp rfl
  have hl : 2^(k+1)≤y ∧ y<2^((k+1)+1) := by
    rw [Nat.pow_succ 2 (k+1)]
    have hq : 2^(k+1)=2^k*2 := by rw [Nat.pow_succ]
    constructor <;> omega
  have he : y.log2=k+1 := (Nat.log2_eq_iff hy).mpr hl
  simp [Nat.size,hy,hp,he,k]

theorem stepExact {p : Nat} (test : Code (p+1)) (x : Args p) (z u : Nat) :
    evalCode (scanStep test) (push z (push u x)) =
      z+evalCode test (push u.size x)*(u.size+1) := by
  change z+evalCode test (fun j=>evalTerm (Fin.cases (lenT (.var 1)) (fun j=>.var j.succ.succ) j) (push z (push u x)))*(u.size+1)=_
  have he : (fun j=>evalTerm (Fin.cases (lenT (.var 1)) (fun j=>.var j.succ.succ) j) (push z (push u x)))=push u.size x := by
    funext j; cases j using Fin.cases <;> rfl
  rw [he]

theorem push_tail {p : Nat} (u : Nat) (x : Args p) : tail (push u x)=x := by funext j; rfl
theorem push_zero {p : Nat} (u : Nat) (x : Args p) : push u x 0=u := rfl

theorem scanRec {p : Nat} (test : Code (p+1)) (x : Args p) (y : Nat) (hy : y≠0) :
    evalCode (scan test) (push y x) =
      capValue (evalCode (scan test) (push (y/2) x)+
        evalCode test (push (y/2).size x)*((y/2).size+1)) y.size := by
  change recValue (evalCode (.compose C0)) (evalCode (scanStep test))
    (evalCode (scanStep test)) (evalCode (.compose (lenT (.var 0))))
    (tail (push y x)) (push y x 0)=_
  rw [push_tail,push_zero,recValue,dif_neg hy]
  simp only [ite_self,stepExact]
  rfl

theorem scanZero {p : Nat} (test : Code (p+1)) (x : Args p) :
    evalCode (scan test) (push 0 x)=0 := by
  change recValue (evalCode (.compose C0)) (evalCode (scanStep test))
    (evalCode (scanStep test)) (evalCode (.compose (lenT (.var 0))))
    (tail (push 0 x)) (push 0 x 0)=0
  rw [push_tail,push_zero,recValue,dif_pos rfl]
  rfl

-- The test can be any ordinary intrinsic Code. Uniqueness is a separate
-- verified public invariant (not inferred from a guessed hit alone).
theorem scanExact {p : Nat} (test : Code (p+1)) (x : Args p) (c : Nat)
    (y : Nat) (ht : ∀ i, i<y.size → evalCode test (push i x)=if i=c then 1 else 0) :
    evalCode (scan test) (push y x)=if c<y.size then c+1 else 0 := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hy : y=0
    · subst y; rw [scanZero]; rfl
    rw [scanRec test x y hy]
    have hs := sizeHalf y hy
    have ht' : ∀ i, i<(y/2).size → evalCode test (push i x)=if i=c then 1 else 0 := by
      intro i h; exact ht i (by omega)
    rw [ih (y/2) (by omega) ht',ht _ (by omega)]
    by_cases hc : c<(y/2).size
    · have hn : (y/2).size≠c := by omega
      simp [hc,hn,show c<y.size by omega,capValue,show c+1≤y.size by omega]
    · by_cases he : (y/2).size=c
      · simp [hc,he,show c<y.size by omega,capValue,show c+1≤y.size by omega]
      · simp [hc,he,show ¬ c<y.size by omega,capValue]

-- A candidate certificate i has public bounds and a public accepted hit.
-- In addition the actual source budget must cover that public bound and
-- the test must be Boolean with no other hit throughout the scanned range.
theorem certifiedSearch {p : Nat} (test : Code (p+1)) (x : Args p)
    (budget bound c : Nat) (hBound : c<bound) (hPaid : bound≤budget.size)
    (hHit : evalCode test (push c x)=1)
    (hZero : ∀ i, i≠c → evalCode test (push i x)=0) :
    evalCode (scan test) (push budget x)=c+1 := by
  rw [scanExact test x c budget]
  · simp [show c<budget.size by omega]
  · intro i _
    by_cases hi : i=c
    · subst i; simp [hHit]
    · simp [hi,hZero i hi]

#print axioms sizeHalf
#print axioms stepExact
#print axioms scanRec
#print axioms scanZero
#print axioms scanExact
#print axioms certifiedSearch

-- The compact certificate check never accesses the private paid word,
-- nor materializes a unary bound of length 2^m. m is a paid public size.
def certCheck {p : Nat} (test : Code (p+1)) (x : Args p) (m c : Nat) : Bool :=
  decide (c.size≤m) && decide (evalCode test (push c x)=1)

theorem sizeBound (c m : Nat) (h : c.size≤m) : c<2^m := by
  have hh := numBound (numWord c)
  rw [numericRoundtrip] at hh
  have hl : (numWord c).length=c.size := by simp [numWord]
  rw [hl] at hh
  exact Nat.lt_of_lt_of_le hh (Nat.pow_le_pow_right (by decide) h)

theorem certificateSound {p : Nat} (test : Code (p+1)) (x : Args p) (m c z : Nat)
    (h : certCheck test x m c=true) (hPaid : 2^m≤z.size)
    (hUnique : ∀ i j, evalCode test (push i x)=1 →
      evalCode test (push j x)≠0 → i=j) :
    evalCode (scan test) (push z x)=c+1 := by
  have hh : c.size≤m ∧ evalCode test (push c x)=1 := by simpa [certCheck] using h
  apply certifiedSearch test x z (2^m) c (sizeBound c m hh.1) hPaid hh.2
  intro i hi
  by_cases hn : evalCode test (push i x)=0
  · exact hn
  · exact False.elim (hi ((hUnique c i hh.2 hn).symm))

theorem certificateUnique {p : Nat} (test : Code (p+1)) (x : Args p) (m c c' : Nat)
    (h : certCheck test x m c=true) (h' : certCheck test x m c'=true)
    (hUnique : ∀ i j, evalCode test (push i x)=1 →
      evalCode test (push j x)≠0 → i=j) : c=c' := by
  have hh : c.size≤m ∧ evalCode test (push c x)=1 := by simpa [certCheck] using h
  have hh' : c'.size≤m ∧ evalCode test (push c' x)=1 := by simpa [certCheck] using h'
  exact hUnique c c' hh.2 (by omega)

-- Compose a finite list of certified source search occurrences with
-- arbitrary actual ordinary code; qualifying expensive searches are
-- replaced by their short public certificate values simultaneously.
theorem compositeSound {p k : Nat} (g : Code k) (tests : Fin k→Code (p+1))
    (xs : Fin k→Args p) (ms cs zs : Args k)
    (hc : ∀ i, certCheck (tests i) (xs i) (ms i) (cs i)=true)
    (hp : ∀ i, 2^(ms i)≤(zs i).size)
    (hu : ∀ i a b, evalCode (tests i) (push a (xs i))=1 →
      evalCode (tests i) (push b (xs i))≠0 → a=b) :
    evalCode g (fun i=>evalCode (scan (tests i)) (push (zs i) (xs i)))=
      evalCode g (fun i=>cs i+1) := by
  congr 1; funext i
  exact certificateSound (tests i) (xs i) _ _ _ (hc i) (hp i) (hu i)

def maskTest : Code 2 := .compose (unary parityCode (mspT (.var 1) (.var 0)))

theorem maskTestExact (i a : Nat) : evalCode maskTest (push i (fun _=>a))=(a >>> i)%2 := by
  change ev1 parityCode (a >>> i)=(a >>> i)%2
  exact parityExact _

#eval evalCode (scan maskTest) (push 4096 (fun _=>16))
#eval certCheck maskTest (fun _=>16) 3 4
#eval certCheck maskTest (fun _=>16) 3 5
#eval evalCode (scan maskTest) (push 8 (fun _=>16))
#print axioms maskTestExact

#print axioms sizeBound
#print axioms certificateSound
#print axioms certificateUnique
#print axioms compositeSound

end R2137
