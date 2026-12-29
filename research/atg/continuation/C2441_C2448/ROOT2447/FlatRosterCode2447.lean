import FlatRecipes2447
import CheckArithmetic

/-! For each fixed flattened recipe, a genuine formed row function
enumerates all needed advice tuples by mixed-radix digits of one
numeric index. The base is a fixed polynomial of the actual unary
seed length, the external degree is fixed by the recipe. Thus this
is not merely a cardinality assertion. A dynamic serializer of the
whole roster and uniform stage linking remain separate. -/
namespace ATG.AdviceNative2431
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVProof
open ATG.BinaryPVCut G2436 Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

instance flatCountable : Countable FlatRecipe := by
  let f : FlatRecipe → Σ n : Nat, Term (n+1) × (Fin n→Nat) :=
    fun x => ⟨x.n,x.term,x.exp⟩
  apply (show Function.Injective f from ?_).countable
  intro a b h
  cases a; cases b
  simp [f] at h
  rcases h with ⟨rfl,ht,he⟩
  rfl

theorem flat_enumeration : ∃ g : Nat→FlatRecipe, Function.Surjective g := by
  letI : Nonempty FlatRecipe := ⟨⟨0,.var 0,Fin.elim0⟩⟩
  exact exists_surjective_nat FlatRecipe

theorem seed_size_exact (m : Nat) : (seed m).size=m := by
  induction m with
  | zero => simp [seed]
  | succ m ih =>
    have hs : seed (m+1)=2*seed m+1 := by
      unfold seed
      rw [Nat.pow_succ]
      have hp:=Nat.two_pow_pos m
      omega
    have hpos : seed (m+1)≠0 := by omega
    have hh := ATG.BinaryPVBaseAxioms.size_half (seed (m+1)) hpos
    change (seed (m+1)).size=(seed (m+1)/2^1).size+1 at hh
    rw [show seed (m+1)/2^1=seed m by rw [hs,pow_one]; omega] at hh
    exact hh.trans (congrArg (·+1) ih)

def fixedPowTerm {n : Nat} (a : Term n) : Nat→Term n
  | 0 => one
  | k+1 => mul (fixedPowTerm a k) a

theorem fixedPowTerm_exact {n : Nat} (a : Term n) (k : Nat) (x : Args n) :
    evalTerm (fixedPowTerm a k) x=(evalTerm a x)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change evalTerm (fixedPowTerm a k) x * evalTerm a x = _
    rw [ih,Nat.pow_succ]

def flatDegree (r : FlatRecipe) : Nat := ∑ j, r.exp j
def flatBase (r : FlatRecipe) (m : Nat) : Nat := (m+2)^(flatDegree r)+1
def flatBaseTerm (r : FlatRecipe) : Term 2 :=
  succ (fixedPowTerm (add (len (.var 1)) (succ one)) (flatDegree r))

theorem flatBaseTerm_exact (r : FlatRecipe) (m i : Nat) :
    evalTerm (flatBaseTerm r) ![i,seed m]=flatBase r m := by
  change evalTerm (fixedPowTerm (add (len (.var 1)) (succ one)) (flatDegree r)) ![i,seed m]+1=_
  rw [fixedPowTerm_exact]
  change ((seed m).size+2)^_+1=_
  rw [seed_size_exact]; rfl

def digitTermFixed (r : FlatRecipe) (j : Fin r.n) : Term 2 :=
  modTerm (divTerm (.var 0) (fixedPowTerm (flatBaseTerm r) j.val)) (flatBaseTerm r)

theorem digitTermFixed_exact (r : FlatRecipe) (j : Fin r.n) (m i : Nat) :
    evalTerm (digitTermFixed r j) ![i,seed m]=i/(flatBase r m)^j.val % (flatBase r m) := by
  rw [digitTermFixed,modTerm_exact,divTerm_exact,fixedPowTerm_exact,flatBaseTerm_exact]
  rfl

def flatRowTerm (r : FlatRecipe) : Term 2 :=
  substTerm (Fin.cases (.var 1) (digitTermFixed r)) r.term

theorem flatRowTerm_exact (r : FlatRecipe) (m i : Nat) :
    evalTerm (flatRowTerm r) ![i,seed m] =
      evalFlat r m (fun j=>i/(flatBase r m)^j.val%(flatBase r m)) := by
  unfold flatRowTerm evalFlat
  rw [G2436.eval_subst]
  congr 1
  funext j
  cases j using Fin.cases
  · rfl
  · rename_i j
    exact digitTermFixed_exact r j m i

/-- Pack any exactly bounded finite tuple into a natural index. -/
theorem allDigits {n : Nat} (B : Nat) (hB : 0<B) (a : Fin n→Nat)
    (ha : ∀ j,a j<B) :
    ∃ i<B^n, ∀ j : Fin n, i/B^j.val%B=a j := by
  induction n with
  | zero => exact ⟨0,by simp,fun j=>Fin.elim0 j⟩
  | succ n ih =>
    let tail : Fin n→Nat := fun j=>a j.succ
    obtain ⟨i,hi,hdi⟩:=ih tail (fun j=>ha j.succ)
    refine ⟨a 0+B*i,?_,?_⟩
    · rw [Nat.pow_succ]
      calc
        a 0+B*i < B+B*i := Nat.add_lt_add_right (ha 0) _
        _ = B*(i+1) := by rw [Nat.mul_add]; omega
        _ ≤ B*B^n := Nat.mul_le_mul_left _ (by omega)
        _ = B^n*B := Nat.mul_comm _ _
    · intro j
      cases j using Fin.cases
      · change (a 0+B*i)/B^0%B=a 0
        simp [Nat.mod_eq_of_lt (ha 0)]
      · rename_i j
        change (a 0+B*i)/B^(j.val+1)%B=a j.succ
        rw [Nat.pow_succ,Nat.mul_comm (B^j.val) B,←Nat.div_div_eq_div_mul]
        have hd : (a 0+B*i)/B=i := by
          rw [Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt (ha 0),Nat.zero_add]
        rw [hd]
        exact hdi j

theorem flatRow_covers (r : FlatRecipe) (m : Nat) (a : Fin r.n→Nat)
    (ha : ∀ j,a j≤(m+2)^(r.exp j)) :
    ∃ i<(flatBase r m)^r.n,evalTerm (flatRowTerm r) ![i,seed m]=evalFlat r m a := by
  have hB : 0<flatBase r m := Nat.zero_lt_succ _
  have hb : ∀ j,a j<flatBase r m := by
    intro j
    apply Nat.lt_succ_of_le
    exact (ha j).trans (Nat.pow_le_pow_right (by omega)
      (Finset.single_le_sum (f:=r.exp) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)))
  obtain ⟨i,hi,he⟩:=allDigits (flatBase r m) hB a hb
  refine ⟨i,hi,?_⟩
  rw [flatRowTerm_exact,funext he]

theorem represented_row_coverage (U : Ultrafilter Nat) {x : Seq} (h : represented U x) :
    ∃ r : FlatRecipe, ∀ᶠ m in (U : Filter Nat),
      ∃ i<(flatBase r m)^r.n, x m=evalTerm (flatRowTerm r) ![i,seed m] := by
  obtain ⟨r,a,ha,he⟩:=represented_flat U h
  refine ⟨r,he.mono (fun m hm=>?_ )⟩
  obtain ⟨i,hi,hr⟩:=flatRow_covers r m (fun j=>a j m) (fun j=>ha j m)
  exact ⟨i,hi,hm.trans hr.symm⟩

theorem flatRow_count_bound (r : FlatRecipe) (m : Nat) :
    (flatBase r m)^r.n≤(m+2)^((flatDegree r+1)*r.n) := by
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_left
  unfold flatBase
  apply Nat.le_trans (m:=(m+2)^flatDegree r*2)
  · have hp : 1≤(m+2)^flatDegree r := Nat.one_le_pow _ _ (by omega)
    omega
  · rw [Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)

#print axioms flat_enumeration
#print axioms seed_size_exact
#print axioms flatRowTerm_exact
#print axioms allDigits
#print axioms flatRow_covers
#print axioms represented_row_coverage
#print axioms flatRow_count_bound
end
end ATG.AdviceNative2431
