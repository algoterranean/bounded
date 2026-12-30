import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The natural untagged sign-correlation cut variety, over the integers.
The witness is exactly a signed rank-one correlation matrix. No circuit,
instance provenance, or hidden source valuation is part of its validity test.
The results are finite standard mathematics, not bounded-theory proofs. -/
namespace ATG.GeoCutRank1099
open scoped BigOperators

abbrev Vertex (n:Nat) := Fin (n+1)
abbrev SignWord (n:Nat) := Vertex n → Int
abbrev CutMatrix (n:Nat) := Vertex n → Vertex n → Int

def IsSign (x:Int):Prop := x=1∨x=(-1)
def SignWordOK {n:Nat}(s:SignWord n):Prop := ∀ i,IsSign (s i)
def Corr {n:Nat}(s:SignWord n):CutMatrix n := fun i j=>s i*s j

def CutVariety {n:Nat}(X:CutMatrix n):Prop :=
  (∀ i j,IsSign (X i j))∧
  (∀ i j,X i j=X j i)∧(∀ i,X i i=1)∧
  (∀ i j k l,X i k*X j l=X i l*X j k)

def NormalizedFactor {n:Nat}(X:CutMatrix n)(s:SignWord n):Prop :=
  SignWordOK s ∧ s 0=1 ∧ X=Corr s

theorem sign_mul {a b:Int}(ha:IsSign a)(hb:IsSign b):IsSign (a*b):=by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [IsSign]

theorem sign_sq {a:Int}(ha:IsSign a):a*a=1:=by
  rcases ha with rfl|rfl <;> norm_num

theorem sign_neg {a:Int}(ha:IsSign a):IsSign (-a):=by
  rcases ha with rfl|rfl <;> norm_num [IsSign]

theorem corr_variety {n:Nat}(s:SignWord n)(hs:SignWordOK s):CutVariety (Corr s):=by
  refine ⟨fun i j=>sign_mul (hs i) (hs j),?_,fun i=>sign_sq (hs i),?_⟩
  · intro i j
    unfold Corr
    ring
  · intro i j k l
    unfold Corr
    ring

theorem variety_normalized_factor {n:Nat}(X:CutMatrix n)(h:CutVariety X):
    NormalizedFactor X (fun i=>X i 0):=by
  obtain ⟨hSign,hSym,hDiag,hMinors⟩:=h
  refine ⟨fun i=>hSign i 0,hDiag 0,?_⟩
  funext i j
  have he:=hMinors i 0 j 0
  unfold Corr
  rw [hDiag 0,mul_one,hSym 0 j] at he
  exact he

theorem normalized_factor_unique {n:Nat}(X:CutMatrix n)(s t:SignWord n)
    (hs:NormalizedFactor X s)(ht:NormalizedFactor X t):s=t:=by
  funext i
  have he:Corr s i 0=Corr t i 0:=by rw [←hs.2.2,←ht.2.2]
  simpa [Corr,hs.2.1,ht.2.1] using he

theorem cut_variety_iff_unique_factor {n:Nat}(X:CutMatrix n):CutVariety X↔
    ∃! s:SignWord n,NormalizedFactor X s:=by
  constructor
  · intro h
    refine ⟨fun i=>X i 0,variety_normalized_factor X h,?_⟩
    intro t ht
    exact normalized_factor_unique X t _ ht (variety_normalized_factor X h)
  · rintro ⟨s,hs,_⟩
    rw [hs.2.2]
    exact corr_variety s hs.1

def diagFlip {n:Nat}(i j:Vertex n):Int := if i=j then -1 else 1
def FlipSign {n:Nat}(i:Vertex n)(s:SignWord n):SignWord n := fun j=>diagFlip i j*s j
def FlipMatrix {n:Nat}(i:Vertex n)(X:CutMatrix n):CutMatrix n :=
  fun j k=>diagFlip i j*X j k*diagFlip i k

theorem diag_flip_sign {n:Nat}(i j:Vertex n):IsSign (diagFlip i j):=by
  unfold diagFlip
  split <;> simp [IsSign]

theorem flip_sign_ok {n:Nat}(i:Vertex n)(s:SignWord n)(hs:SignWordOK s):SignWordOK (FlipSign i s):=by
  intro j
  exact sign_mul (diag_flip_sign i j) (hs j)

theorem flip_corr {n:Nat}(i:Vertex n)(s:SignWord n):FlipMatrix i (Corr s)=Corr (FlipSign i s):=by
  funext j k
  unfold FlipMatrix Corr FlipSign
  ring

theorem matrix_flip_involutive {n:Nat}(i:Vertex n)(X:CutMatrix n):FlipMatrix i (FlipMatrix i X)=X:=by
  funext j k
  unfold FlipMatrix
  have hj:=sign_sq (diag_flip_sign i j)
  have hk:=sign_sq (diag_flip_sign i k)
  calc
    _ = (diagFlip i j*diagFlip i j)*X j k*(diagFlip i k*diagFlip i k) := by ring
    _ = X j k := by rw [hj,hk,one_mul,mul_one]

theorem flip_variety {n:Nat}(i:Vertex n)(X:CutMatrix n)(h:CutVariety X):CutVariety (FlipMatrix i X):=by
  obtain ⟨s,hs,_⟩:=(cut_variety_iff_unique_factor X).mp h
  rw [hs.2.2,flip_corr i s]
  exact corr_variety _ (flip_sign_ok i s hs.1)

theorem flip_entry {n:Nat}(i j k:Vertex n)(X:CutMatrix n):
    FlipMatrix i X j k=if (i=j∧i≠k)∨(i≠j∧i=k) then -X j k else X j k:=by
  by_cases hj:i=j <;> by_cases hk:i=k <;> simp_all [FlipMatrix,diagFlip]

theorem product_code {a b:Int}(ha:IsSign a)(hb:IsSign b):
    (a*b=(-1)↔a≠b)∧1-a*b=(if a≠b then 2 else 0):=by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

/-- Count each unordered pair once. The weight table may contain arbitrary
signed integer weights; no symmetry promise is needed in the unused half. -/
def cutScore {n:Nat}(w:CutMatrix n)(s:SignWord n):Int :=
  ∑ i, ∑ j, if i<j ∧ s i≠s j then w i j else 0

/-- Unscaled integer linear objective on the correlation variety; exactly
twice the ordinary weighted cut score, including signed weights. -/
def linearEnergy {n:Nat}(w X:CutMatrix n):Int :=
  ∑ i,∑ j,if i<j then w i j*(1-X i j) else 0

theorem energy_corr {n:Nat}(w:CutMatrix n)(s:SignWord n)(hs:SignWordOK s):
    linearEnergy w (Corr s)=2*cutScore w s:=by
  classical
  unfold linearEnergy cutScore
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h:1-s i*s j=(if s i≠s j then 2 else 0):=(product_code (hs i) (hs j)).2
  unfold Corr
  rw [h]
  by_cases hij:i<j <;> by_cases he:s i≠s j <;> simp [hij,he] <;> ring

/-- The linear energy change under D_i X D_i is supported exactly on
unordered pairs incident to i. This identity holds for every integer matrix,
without assuming it is a sign correlation. -/
def incidentSum {n:Nat}(w X:CutMatrix n)(i:Vertex n):Int :=
  ∑ j,∑ k,if j<k ∧ (i=j∨i=k) then w j k * X j k else 0

theorem energy_flip_incident {n:Nat}(w X:CutMatrix n)(i:Vertex n):
    linearEnergy w (FlipMatrix i X)-linearEnergy w X=2*incidentSum w X i:=by
  classical
  unfold linearEnergy incidentSum
  simp only [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [flip_entry]
  by_cases hlt:j<k
  · have hne:j≠k:=ne_of_lt hlt
    by_cases hj:i=j <;> by_cases hk:i=k <;> simp_all <;> ring
  · simp [hlt]

def SignLocal {n:Nat}(w:CutMatrix n)(s:SignWord n):Prop :=
  SignWordOK s∧∀ i,cutScore w (FlipSign i s)≤cutScore w s

def CutLocal {n:Nat}(w X:CutMatrix n):Prop :=
  CutVariety X∧∀ i,linearEnergy w (FlipMatrix i X)≤linearEnergy w X

theorem local_iff_incident {n:Nat}(w X:CutMatrix n):
    CutLocal w X↔CutVariety X∧∀ i,incidentSum w X i≤0:=by
  constructor
  · rintro ⟨hV,h⟩
    refine ⟨hV,?_⟩
    intro i
    have he:=energy_flip_incident w X i
    have hh:=h i
    omega
  · rintro ⟨hV,h⟩
    refine ⟨hV,?_⟩
    intro i
    have he:=energy_flip_incident w X i
    have hh:=h i
    omega

theorem local_corr_iff {n:Nat}(w:CutMatrix n)(s:SignWord n)(hs:SignWordOK s):
    CutLocal w (Corr s)↔SignLocal w s:=by
  constructor
  · rintro ⟨_,h⟩
    refine ⟨hs,?_⟩
    intro i
    have he:=h i
    rw [flip_corr,energy_corr w _ (flip_sign_ok i s hs),energy_corr w s hs] at he
    omega
  · rintro ⟨_,h⟩
    refine ⟨corr_variety s hs,?_⟩
    intro i
    rw [flip_corr,energy_corr w _ (flip_sign_ok i s hs),energy_corr w s hs]
    have he:=h i
    omega

theorem cut_local_iff_normalized_sign {n:Nat}(w X:CutMatrix n):
    CutLocal w X↔∃ s:SignWord n,s 0=1∧SignLocal w s∧X=Corr s:=by
  constructor
  · intro h
    obtain ⟨s,hs,_⟩:=(cut_variety_iff_unique_factor X).mp h.1
    have hh:CutLocal w (Corr s):=hs.2.2 ▸ h
    exact ⟨s,hs.2.1,(local_corr_iff w s hs.1).mp hh,hs.2.2⟩
  · rintro ⟨s,_,hs,rfl⟩
    exact (local_corr_iff w s hs.1).mpr hs

def boolSign (b:Bool):Int:=if b then 1 else -1
def boolToSign {n:Nat}(s:Vertex n→Bool):SignWord n:=fun i=>boolSign (s i)
def bitFlip {n:Nat}(i:Vertex n)(s:Vertex n→Bool):Vertex n→Bool:=fun j=>if i=j then !s j else s j

theorem bool_to_sign_ok {n:Nat}(s:Vertex n→Bool):SignWordOK (boolToSign s):=by
  intro i
  unfold boolToSign boolSign
  cases s i <;> simp [IsSign]

theorem bool_flip_exact {n:Nat}(i:Vertex n)(s:Vertex n→Bool):
    boolToSign (bitFlip i s)=FlipSign i (boolToSign s):=by
  funext j
  by_cases h:i=j <;> cases hb:s j <;> simp [boolToSign,bitFlip,FlipSign,diagFlip,boolSign,h,hb]

/-- Finite maximization establishes totality for every integer weight table,
with no computational search assumption. -/
theorem finite_cut_local {n:Nat}(w:CutMatrix n):∃ X,CutLocal w X:=by
  classical
  obtain ⟨s,_,hmax⟩:=Finset.exists_max_image (Finset.univ : Finset (Vertex n→Bool))
    (fun s=>cutScore w (boolToSign s)) Finset.univ_nonempty
  have hs:=bool_to_sign_ok s
  refine ⟨Corr (boolToSign s),(local_corr_iff w _ hs).mpr ⟨hs,?_⟩⟩
  intro i
  rw [←bool_flip_exact i s]
  exact hmax (bitFlip i s) (Finset.mem_univ _)

#print axioms cut_variety_iff_unique_factor
#print axioms flip_corr
#print axioms matrix_flip_involutive
#print axioms flip_variety
#print axioms flip_entry
#print axioms energy_corr
#print axioms energy_flip_incident
#print axioms local_iff_incident
#print axioms local_corr_iff
#print axioms cut_local_iff_normalized_sign
#print axioms finite_cut_local
end ATG.GeoCutRank1099
