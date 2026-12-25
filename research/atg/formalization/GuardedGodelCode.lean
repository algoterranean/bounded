import GuardedEffectivityCardinality

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIBitGuard ATGPaperIIIPureBitLength ATGPaperIIICNExponent
noncomputable section

def tag0 (j : Nat) : Nat := Nat.pair j 0
def tag1 (j a : Nat) : Nat := Nat.pair j a
def tag2 (j a b : Nat) : Nat := Nat.pair j (Nat.pair a b)

def godelTerm : NTerm→Nat
  | .var j=>tag1 0 j
  | .zero=>tag0 1
  | .one=>tag0 2
  | .add a b=>tag2 3 (godelTerm a) (godelTerm b)
  | .mul a b=>tag2 4 (godelTerm a) (godelTerm b)
  | .length j=>tag1 5 j

def godelBound : Formula→Nat
  | .falsum=>tag0 0
  | .truth=>tag0 1
  | .eq a b=>tag2 2 (godelTerm a) (godelTerm b)
  | .strEq a b=>tag2 3 a b
  | .le a b=>tag2 4 (godelTerm a) (godelTerm b)
  | .bit a j=>tag2 5 (godelTerm a) j
  | .not p=>tag1 6 (godelBound p)
  | .and p q=>tag2 7 (godelBound p) (godelBound q)
  | .or p q=>tag2 8 (godelBound p) (godelBound q)
  | .implies p q=>tag2 9 (godelBound p) (godelBound q)
  | .allLE t p=>tag2 10 (godelTerm t) (godelBound p)
  | .someLE t p=>tag2 11 (godelTerm t) (godelBound p)

def godelFull : FullFormula→Nat
  | .bounded p=>tag1 0 (godelBound p)
  | .falsum=>tag0 1
  | .truth=>tag0 2
  | .and p q=>tag2 3 (godelFull p) (godelFull q)
  | .or p q=>tag2 4 (godelFull p) (godelFull q)
  | .implies p q=>tag2 5 (godelFull p) (godelFull q)
  | .not p=>tag1 6 (godelFull p)
  | .allN p=>tag1 7 (godelFull p)
  | .someN p=>tag1 8 (godelFull p)
  | .allS p=>tag1 9 (godelFull p)
  | .someS p=>tag1 10 (godelFull p)

theorem godelTerm_injective : Function.Injective godelTerm := by
  intro a b
  induction a generalizing b <;> cases b <;>
    simp_all [godelTerm,tag0,tag1,tag2,Nat.pair_eq_pair]
  all_goals intros; first | assumption | (apply_assumption <;> assumption) | exact ⟨by apply_assumption <;> assumption,by apply_assumption <;> assumption⟩

theorem godelBound_injective : Function.Injective godelBound := by
  intro a b
  induction a generalizing b <;> cases b <;>
    simp_all [godelBound,tag0,tag1,tag2,Nat.pair_eq_pair,godelTerm_injective.eq_iff]
  all_goals intros; first | assumption | (apply_assumption <;> assumption) | exact ⟨by apply_assumption <;> assumption,by apply_assumption <;> assumption⟩

theorem godelFull_injective : Function.Injective godelFull := by
  intro a b
  induction a generalizing b <;> cases b <;>
    simp_all [godelFull,tag0,tag1,tag2,Nat.pair_eq_pair,godelBound_injective.eq_iff]
  all_goals intros; first | assumption | (apply_assumption <;> assumption) | exact ⟨by apply_assumption <;> assumption,by apply_assumption <;> assumption⟩

theorem tag1_prim (j : Nat) : Primrec (tag1 j) :=
  Primrec₂.natPair.comp (Primrec.const j) Primrec.id
theorem tag2_prim (j : Nat) : Primrec₂ (tag2 j) :=
  (tag1_prim j).comp₂ Primrec₂.natPair

def powCode (a : Nat) : Nat→Nat
  | 0=>godelTerm .one
  | k+1=>tag2 4 (powCode a k) a

theorem powCode_exact (a : NTerm) (k : Nat) :
    powCode (godelTerm a) k=godelTerm (powTerm a k) := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [powCode,powTerm,godelTerm,ih]

theorem powCode_prim : Primrec₂ powCode := by
  have hstep : Primrec₂ (fun (a : Nat) (v : Nat×Nat)=>tag2 4 v.2 a) :=
    (tag2_prim 4).comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have h := Primrec.nat_rec (Primrec.const (godelTerm .one) : Primrec (fun _ : Nat=>godelTerm .one)) hstep
  apply h.of_eq
  intro a k
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [powCode,ih]

theorem termPow_prim (a : NTerm) : Primrec (fun k=>godelTerm (powTerm a k)) := by
  apply ((powCode_prim).comp (Primrec.const (godelTerm a)) Primrec.id).of_eq
  intro k
  exact powCode_exact a k

def scopePowCode (a : Nat) : Nat→Nat
  | 0=>0
  | k+1=>max (scopePowCode a k) a

theorem scopePowCode_prim : Primrec₂ scopePowCode := by
  have hstep : Primrec₂ (fun (a : Nat) (v : Nat×Nat)=>max v.2 a) :=
    Primrec.nat_max.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have h := Primrec.nat_rec (Primrec.const 0 : Primrec (fun _ : Nat=>0)) hstep
  apply h.of_eq
  intro a k
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [scopePowCode,ih]

theorem scopePow_prim (a : NTerm) : Primrec (fun k=>termScopeBound (powTerm a k)) := by
  apply (scopePowCode_prim.comp (Primrec.const (termScopeBound a)) Primrec.id).of_eq
  intro k
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [id] at ih ⊢
    simp only [scopePowCode,powTerm,termScopeBound,ih]

theorem godelGuard_prim : Primrec (fun ad : Nat×Nat=>godelBound (pureGuard cnExp ad.1 ad.2)) := by
  have h2 := (termPow_prim (.var 2)).comp (Primrec.snd : Primrec (@Prod.snd Nat Nat))
  have h3 := (termPow_prim (.var 3)).comp (Primrec.fst : Primrec (@Prod.fst Nat Nat))
  have h₁ := (tag2_prim 4).comp h2 h3
  have h₂ := (tag2_prim 7).comp h₁ (Primrec.const (godelBound (.and (pureAt cnExp 0 2) (pureAt cnExp 1 3))))
  have h₃ := (tag2_prim 7).comp (Primrec.const (godelBound (V0.lt .zero (.var 1)))) h₂
  exact (tag2_prim 7).comp (Primrec.const (godelBound (.le (.var 0) (.var 1)))) h₃

theorem scopeGuard_prim : Primrec (fun ad : Nat×Nat=>boundedScopeBound (pureGuard cnExp ad.1 ad.2)) := by
  have h2 := (scopePow_prim (.var 2)).comp (Primrec.snd : Primrec (@Prod.snd Nat Nat))
  have h3 := (scopePow_prim (.var 3)).comp (Primrec.fst : Primrec (@Prod.fst Nat Nat))
  have h₁ := Primrec.nat_max.comp h2 h3
  have h₂ := Primrec.nat_max.comp h₁ (Primrec.const (boundedScopeBound (.and (pureAt cnExp 0 2) (pureAt cnExp 1 3))))
  have h₃ := Primrec.nat_max.comp (Primrec.const (boundedScopeBound (V0.lt .zero (.var 1)))) h₂
  exact Primrec.nat_max.comp (Primrec.const (boundedScopeBound (.le (.var 0) (.var 1)))) h₃

theorem godelGrant_prim (m : Nat) :
    Primrec (fun ad : Nat×Nat=>godelFull (guardedNativeGrant ad.1 ad.2 m)) :=
  (tag2_prim 5).comp ((tag1_prim 0).comp godelGuard_prim) (Primrec.const (godelFull (ATGPaperIIINativeOnly.nativeOnly m)))

theorem scopeGrant_prim (m : Nat) :
    Primrec (fun ad : Nat×Nat=>fullScopeBound (guardedNativeGrant ad.1 ad.2 m)) :=
  Primrec.nat_max.comp scopeGuard_prim (Primrec.const (fullScopeBound (ATGPaperIIINativeOnly.nativeOnly m)))

def closeCode (j a : Nat) : Nat→Nat
  | 0=>a
  | k+1=>tag1 j (closeCode j a k)

theorem closeCode_prim (j : Nat) : Primrec₂ (closeCode j) := by
  have hstep : Primrec₂ (fun (_ : Nat) (v : Nat×Nat)=>tag1 j v.2) :=
    (tag1_prim j).comp (Primrec.snd.comp Primrec.snd)
  have h := Primrec.nat_rec (Primrec.id : Primrec (id : Nat→Nat)) hstep
  apply h.of_eq
  intro a k
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [closeCode,ih]

theorem closeCodeN (p : FullFormula) (k : Nat) :
    closeCode 7 (godelFull p) k=godelFull (closeN k p) := by
  induction k <;> simp_all [closeCode,closeN,godelFull]
theorem closeCodeS (p : FullFormula) (k : Nat) :
    closeCode 9 (godelFull p) k=godelFull (closeS k p) := by
  induction k <;> simp_all [closeCode,closeS,godelFull]

/-- Actual closed native-grant probe generation is primitive recursive
    for each separately fixed modulus. This is no generic assumed code
    generation interface: godelFull and universalClose are explicit. -/
theorem closedProbe_prim (m : Nat) :
    Primrec (fun ad : Nat×Nat=>godelFull (universalClose (guardedNativeGrant ad.1 ad.2 m))) := by
  let f := fun ad : Nat×Nat=>guardedNativeGrant ad.1 ad.2 m
  have hg : Primrec (fun ad=>godelFull (f ad)) := godelGrant_prim m
  have hs : Primrec (fun ad=>fullScopeBound (f ad)) := scopeGrant_prim m
  apply ((closeCode_prim 7).comp ((closeCode_prim 9).comp hg hs) hs).of_eq
  intro ad
  change closeCode 7 (closeCode 9 (godelFull (f ad)) (fullScopeBound (f ad))) (fullScopeBound (f ad))=_
  rw [closeCodeS,closeCodeN]
  rfl

#print axioms godelTerm_injective
#print axioms godelBound_injective
#print axioms godelFull_injective
#print axioms powCode_prim
#print axioms termPow_prim
#print axioms scopePowCode_prim
#print axioms scopePow_prim
#print axioms godelGuard_prim
#print axioms scopeGuard_prim
#print axioms godelGrant_prim
#print axioms scopeGrant_prim
#print axioms closeCode_prim
#print axioms closedProbe_prim
end
end ATG.GuardedResourcePrograms
