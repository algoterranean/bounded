import GuardedResourcePrograms

/-! Paper III Rev941 joint mixed-prime resource compiler: the two
prime-prefix operations have separate numerical caps. Compile one
characteristic exactly as modular gates and the other as bounded
truth-table gates. The arbitrary fixed native operation has its own
smaller behavior cap. -/
namespace ATG.GuardedGateCompiler
open ATG.CoordinateResourcePrograms ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.BoundedFormulaCircuit ATG.TwoSorted
open scoped BigOperators
noncomputable section

/-- Gate-level numeric cap test; no promise about the actual input. -/
def capFilter {m : Nat} {H : Nat→Nat} {r : Nat→List Bool→Nat}
    {P : Nat→List Bool→Nat→Prop}
    (A : Family m H (fun n X w=>w=r n X)) (F : Family m H P)
    (L : Nat→Nat) (hL : Growth L) (hr : ∀ n X,X.length ≤ n+2 → r n X ≤ L n)
    (K : Nat→Nat) : Family m H (fun n X w=>r n X≤K n ∧ P n X w) := by
  let R := (A.reindex (fun _ (q : Nat×Nat)=>q.2)).both
    ((Family.static (fun n (q : Nat×Nat)=>q.2≤K n)).both (F.reindex (fun _ (q : Nat×Nat)=>q.1)))
  apply (R.any (fun n=>L n+1) (growth_add hL (growth_const 1))).congr
  intro n X hx w
  change (∃ i<L n+1,i=r n X ∧ i≤K n ∧ P n X w)↔_
  constructor
  · rintro ⟨i,hi,rfl,hk,hp⟩
    exact ⟨hk,hp⟩
  · rintro ⟨hk,hp⟩
    exact ⟨r n X,by have he:=hr n X hx; omega,rfl,hk,hp⟩

def gatedPrimeWord (m K r : Nat) (X : List Bool) : List Bool :=
  if r≤K then primeWord m r X else []

theorem gatedPrimeWord_bit {m K r w : Nat} (X : List Bool) :
    rawBit w (gatedPrimeWord m K r X) ↔ r≤K ∧ rawBit w (primeWord m r X) := by
  unfold gatedPrimeWord
  split <;> simp_all [rawBit]

/-- Own-prime prefix uses exact modular gates, with its cap tested in
ordinary gates. No truth table of own-prime arity is charged to the
other-prime small-cap budget. -/
def gatedOwnPrefixF {m : Nat} {H : Nat→Nat} (hm : 0<m)
    {r : Nat→List Bool→Nat} {f : Nat→List Bool→List Bool}
    (A : Family m H (fun n X w=>w=r n X)) (B : Family m H (fun n X w=>rawBit w (f n X)))
    (L K : Nat→Nat) (hL : Growth L) (hr : ∀ n X,X.length ≤ n+2 → r n X ≤ L n) :
    Family m H (fun n X w=>rawBit w (gatedPrimeWord m (K n) (r n X) (f n X))) :=
  (capFilter A (prefixWordF hm A B L hL hr) L hL hr K).congr
    (fun n X _ w=>(gatedPrimeWord_bit (f n X)).symm)

/-- Opposite-modulus single gate is an actual finite truth table over
only the queried prefix bits. Its arity is explicitly capped by H. -/
def smallResidueF {m : Nat} {H : Nat→Nat} (q : Nat)
    {f : Nat→List Bool→List Bool}
    (F : Family m H (fun n X w=>rawBit w (f n X))) (L : Nat→Nat) (hL : Growth L) :
    Family m H (fun n X w=>w≤L n ∧ w/q≤H n ∧ ones (f n X) (w/q)%q=w%q) := by
  classical
  let P := F.reindex (fun _ (z : Nat×Nat)=>z.2)
  let ar (n w : Nat) := min (w/q) (min (L n) (H n))
  let T := P.table ar L hL (fun n w=>(min_le_right _ _).trans (min_le_left _ _))
    (fun n w=>(min_le_right _ _).trans (min_le_right _ _))
    (fun n w b=>decide ((Finset.univ.filter (fun i=>b i=true)).card%q=w%q))
  let J := (Family.static (fun n w=>w≤L n ∧ w/q≤H n)).both T
  apply J.congr
  intro n X hx w
  constructor
  · rintro ⟨⟨hw,hH⟩,hT⟩
    refine ⟨hw,hH,?_⟩
    have hL' : w/q≤L n := (Nat.div_le_self _ _).trans hw
    have ha : ar n w=w/q := by simp [ar,min_eq_left (le_min hL' hH)]
    unfold tableProp at hT
    simp only [decide_eq_true_eq] at hT
    change (Finset.univ.filter (fun i : Fin (ar n w)=>rawBit i.val (f n X))).card%q=w%q at hT
    rw [ha] at hT
    rw [ones_filter]
    exact hT
  · rintro ⟨hw,hH,hm⟩
    refine ⟨⟨hw,hH⟩,?_⟩
    have hL' : w/q≤L n := (Nat.div_le_self _ _).trans hw
    have ha : ar n w=w/q := by simp [ar,min_eq_left (le_min hL' hH)]
    unfold tableProp
    simp only [decide_eq_true_eq]
    change (Finset.univ.filter (fun i : Fin (ar n w)=>rawBit i.val (f n X))).card%q=w%q
    rw [ha]
    rw [ones_filter] at hm
    exact hm

/-- Other-prime prefix uses the exact bounded truth-table gate only if
its requested prefix is within the separate behavior cap K≤H. -/
def gatedSmallPrefixF {m : Nat} {H : Nat→Nat} (q : Nat) (hq : 0<q)
    {r : Nat→List Bool→Nat} {f : Nat→List Bool→List Bool}
    (A : Family m H (fun n X w=>w=r n X)) (B : Family m H (fun n X w=>rawBit w (f n X)))
    (L K : Nat→Nat) (hL : Growth L) (hr : ∀ n X,X.length ≤ n+2 → r n X ≤ L n)
    (hK : ∀ n,K n≤H n) :
    Family m H (fun n X w=>rawBit w (gatedPrimeWord q (K n) (r n X) (f n X))) := by
  let W n := (L n+1)*q+1
  have hW : Growth W := growth_add (growth_mul (growth_add hL (growth_const 1)) (growth_const q)) (growth_const 1)
  let M := smallResidueF q B W hW
  let J := (A.reindex (fun _ (z : Nat×Nat)=>z.2)).both
    ((Family.static (fun n (z : Nat×Nat)=>z.2≤K n)).both
      (Family.choose (fun _ (z : Nat×Nat)=>decide (z.1=(z.2+1)*q))
        (Family.static (fun _ (_:Nat×Nat)=>True))
        ((Family.static (fun _ (z : Nat×Nat)=>z.1<(z.2+1)*q)).both (M.reindex (fun _ (z : Nat×Nat)=>z.1)))))
  apply (J.any (fun n=>L n+1) (growth_add hL (growth_const 1))).congr
  intro n X hx w
  change (∃ a<L n+1,a=r n X ∧ a≤K n ∧
    (if decide (w=(a+1)*q) then True else
      w<(a+1)*q ∧ w≤W n ∧ w/q≤H n ∧ ones (f n X) (w/q)%q=w%q))↔_
  rw [gatedPrimeWord_bit,primeWord_bit_exact q _ _ hq]
  constructor
  · rintro ⟨a,ha,rfl,hk,h⟩
    refine ⟨hk,?_⟩
    by_cases hw:w=(r n X+1)*q
    · exact Or.inl hw
    · simp only [hw,decide_false] at h
      exact Or.inr ⟨h.1,h.2.2.2⟩
  · rintro ⟨hk,h⟩
    have hbound := hr n X hx
    refine ⟨r n X,by omega,rfl,hk,?_⟩
    rcases h with he|⟨hw,hm⟩
    · simp [he]
    · have hne : w≠(r n X+1)*q := by omega
      simp only [hne,decide_false]
      have hW' : (r n X+1)*q≤W n := by
        unfold W
        exact (Nat.mul_le_mul_right q (Nat.add_le_add_right hbound 1)).trans (Nat.le_succ _)
      have hdiv := (Nat.div_lt_iff_lt_mul hq).mpr hw
      exact ⟨hw,hw.le.trans hW',(Nat.le_of_lt_succ hdiv).trans (hk.trans (hK n)),hm⟩

/-- Existing physical fixed-native table compiler is reused at large
gate cap H, but a separate actual clock cap K disables its output.
No behavior at T>K is admitted. -/
def gatedNativeWordF {m : Nat} {H : Nat→Nat} {r : Nat→List Bool→Nat} {f : Nat→List Bool→List Bool}
    (E : List Bool) (A : Family m H (fun n X w=>w=r n X))
    (B : Family m H (fun n X w=>rawBit w (f n X)))
    (L S K : Nat→Nat) (hL : Growth L) (hS : Growth S)
    (hr : ∀ n X,X.length ≤ n+2 → r n X ≤ L n)
    (hf : ∀ n X,X.length ≤ n+2 → Canon (f n X) ∧ (f n X).length≤S n)
    (hK : ∀ n,K n≤H n) :
    Family m H (fun n X w=>rawBit w (guardedWord E (K n) (r n X) (f n X))) := by
  apply (capFilter A (nativeWordF E A B L S hL hS hr hf) L hL hr K).congr
  intro n X hx w
  by_cases h:r n X≤K n
  · have h' := h.trans (hK n)
    simp [guardedWord,h,h']
  · simp [guardedWord,h,rawBit]

#print axioms capFilter
#print axioms gatedPrimeWord_bit
#print axioms gatedOwnPrefixF
#print axioms smallResidueF
#print axioms gatedSmallPrefixF
#print axioms gatedNativeWordF
end
end ATG.GuardedGateCompiler
