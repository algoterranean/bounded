import GuardedNativeFamily

/- Countable guarded native resource programs with fixed marked source code,
   actual ordinary semantics and polynomial budgets. Recursive compiler
   admits exact ordinary AND/OR/modular gates and subpower small gates. -/
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.BoundedSelectorEval ATG.BoundedFormulaCircuit
open ATG.CoordinateResourcePrograms ATG.GuardedGateCompiler
noncomputable section
inductive GProgram where
  | base | input | empty | zero | one
  | add : GProgram→GProgram→GProgram
  | mul : GProgram→GProgram→GProgram
  | len : GProgram→GProgram
  | nilN | nilS
  | consN : GProgram→GProgram→GProgram
  | consS : GProgram→GProgram→GProgram
  | select : NTerm→Formula→GProgram→GProgram→GProgram
  | comp : Formula→GProgram→GProgram→GProgram→GProgram
  | primePrefix : GProgram→GProgram→GProgram
  | nativePrefix : List Bool→GProgram→GProgram→GProgram

deriving instance Encodable for GProgram

def run (m : Nat) (H : Nat→Nat) (n : Nat) (X : List Bool) : GProgram→Value
  | .base => .num (n+2)
  | .input => .str (trim X)
  | .empty => .str []
  | .zero => .num 0
  | .one => .num 1
  | .add a b => .num (getN (run m H n X a)+getN (run m H n X b))
  | .mul a b => .num (getN (run m H n X a)*getN (run m H n X b))
  | .len a => .num (getS (run m H n X a)).length
  | .nilN => .nums []
  | .nilS => .strs []
  | .consN a b => .nums (getN (run m H n X a)::getNS (run m H n X b))
  | .consS a b => .strs (getS (run m H n X a)::getSS (run m H n X b))
  | .select t p a b => .num (BoundedSelectorEval.select t p
      (numEnv (run m H n X a)) (strEnv (run m H n X b)))
  | .comp p a b c => .str (trim (BoundedSelectorEval.comp p
      (numEnv (run m H n X a)) (strEnv (run m H n X b)) (getN (run m H n X c))))
  | .primePrefix a b => .str (primeWord m (getN (run m H n X a)) (getS (run m H n X b)))
  | .nativePrefix E a b => .str (guardedWord E (H n) (getN (run m H n X a)) (getS (run m H n X b)))

def budget (m n : Nat) : GProgram→Nat
  | .base | .input => n+2
  | .empty | .zero | .one | .nilN | .nilS => 1
  | .add a b | .consN a b | .consS a b => budget m n a + budget m n b
  | .mul a b => budget m n a*budget m n b
  | .len a => budget m n a
  | .select t p a b => termBound (budget m n a + budget m n b) t
  | .comp p a b c => budget m n c
  | .primePrefix a b => (budget m n a+1)*m+1
  | .nativePrefix E a b => 21*(E.length+budget m n b+budget m n a+4)^2

theorem run_bound (m : Nat) (H : Nat→Nat) (n : Nat) (X : List Bool) (hx : X.length≤n+2) (t : GProgram) :
    Bound (budget m n t) (run m H n X t) := by
  induction t with
  | base => simp [budget,run,Bound]
  | input => exact ⟨trim_canon _,(trim_length X).trans hx⟩
  | empty | zero | one | nilN | nilS => simp [budget,run,Bound,Canon]
  | add a b ha hb => exact Nat.add_le_add (bound_getN ha) (bound_getN hb)
  | mul a b ha hb => exact Nat.mul_le_mul (bound_getN ha) (bound_getN hb)
  | len a ha => exact (bound_getS ha).2
  | consN a b ha hb =>
    change ∀ x∈getN (run m H n X a)::getNS (run m H n X b),x≤budget m n a+budget m n b
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (bound_getN ha).trans (by simp)
    · exact (bound_getNS hb _ hx).trans (by omega)
  | consS a b ha hb =>
    change ∀ x∈getS (run m H n X a)::getSS (run m H n X b),Canon x ∧ x.length≤budget m n a+budget m n b
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨(bound_getS ha).1,(bound_getS ha).2.trans (by simp)⟩
    · exact ⟨(bound_getSS hb _ hx).1,(bound_getSS hb _ hx).2.trans (by omega)⟩
  | select t p a b ha hb =>
    change BoundedSelectorEval.select t p _ _≤_
    apply (select_fits t p _ _).trans
    rw [←tv_correct]
    apply tv_bound
    · intro i
      exact (bound_numEnv ha i).trans (by simp)
    · intro i
      exact (bound_strEnv hb i).2.trans (by omega)
  | comp p a b c ha hb hc =>
    refine ⟨trim_canon _,(trim_length _).trans ?_⟩
    rw [comp_length]
    exact bound_getN hc
  | primePrefix a b ha hb =>
    refine ⟨primeWord_canon _ _ _,(primeWord_length_le _ _ _).trans ?_⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_right m (Nat.add_le_add_right (bound_getN ha) 1)) 1
  | nativePrefix E a b ha hb =>
    refine ⟨guardedWord_canon _ _ _ _,(guardedWord_bound _ _ _ _).trans ?_⟩
    have he : E.length+(getS (run m H n X b)).length+getN (run m H n X a)+4≤
        E.length+budget m n b+budget m n a+4 := by
      have h₁ := (bound_getS hb).2
      have h₂ := bound_getN ha
      omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)

theorem budget_growth (m : Nat) (t : GProgram) : Growth (fun n=>budget m n t) := by
  induction t with
  | base | input => exact growth_base
  | empty | zero | one | nilN | nilS => exact growth_const 1
  | add a b ha hb | consN a b ha hb | consS a b ha hb => exact growth_add ha hb
  | mul a b ha hb => exact growth_mul ha hb
  | len a ha => exact ha
  | select t p a b ha hb => exact termBound_growth (growth_add ha hb) t
  | comp p a b c ha hb hc => exact hc
  | primePrefix a b ha hb => exact growth_add (growth_mul (growth_add ha (growth_const 1)) (growth_const m)) (growth_const 1)
  | nativePrefix E a b ha hb =>
    have h : Growth (fun n=>E.length+budget m n b+budget m n a+4) :=
      growth_add (growth_add (growth_add (growth_const E.length) hb) ha) (growth_const 4)
    simpa [budget,pow_two] using growth_mul (growth_const 21) (growth_mul h h)

theorem run_polynomial (m : Nat) (H : Nat→Nat) (t : GProgram) :
    ∃ e, ∀ n X, X.length≤n+2 → Bound ((n+2)^e) (run m H n X t) := by
  obtain ⟨e,he⟩ := budget_growth m t
  exact ⟨e,fun n X h=>bound_mono (run_bound m H n X h t) (he n)⟩

def programCompiler (m : Nat) (H : Nat→Nat) (hm : 0<m) (t : GProgram) : VF m H (fun n X=>run m H n X t) := by
  induction t with
  | base => exact VF.ofNum (Family.static (fun n w=>w=n+2))
  | input => exact VF.ofStr ((Family.input m H).congr (by intro n X hx w; exact (trim_bit X w).symm))
  | empty => exact VF.ofStr ((Family.static (fun _ (_:Nat)=>False)).congr (by intro n X hx w; simp [rawBit]))
  | zero => exact VF.ofNum (Family.static (fun _ w=>w=0))
  | one => exact VF.ofNum (Family.static (fun _ w=>w=1))
  | nilN => exact VF.ofNums ((Family.static (fun _ (q:Nat×Nat)=>q.2=0)).congr (by intro n X hx q; simp))
  | nilS => exact VF.ofStrs ((Family.static (fun _ (_:Nat×Nat)=>False)).congr (by intro n X hx q; simp [rawBit]))
  | add a b ha hb =>
    exact VF.ofNum (numBinary ha.num hb.num (fun n=>budget m n a) (fun n=>budget m n b)
      (budget_growth m a) (budget_growth m b) (fun n X h=>bound_getN (run_bound m H n X h a))
      (fun n X h=>bound_getN (run_bound m H n X h b)) Nat.add)
  | mul a b ha hb =>
    exact VF.ofNum (numBinary ha.num hb.num (fun n=>budget m n a) (fun n=>budget m n b)
      (budget_growth m a) (budget_growth m b) (fun n X h=>bound_getN (run_bound m H n X h a))
      (fun n X h=>bound_getN (run_bound m H n X h b)) Nat.mul)
  | len a ha =>
    exact VF.ofNum (lengthF ha.str _ (budget_growth m a) (fun n X h=>bound_getS (run_bound m H n X h a)))
  | consN a b ha hb => exact VF.ofNums (consNumF ha.num hb.nums)
  | consS a b ha hb => exact VF.ofStrs (consStrF ha.str hb.strs)
  | select t p a b ha hb =>
    exact VF.ofNum (selectF ha.nums hb.strs t p (fun n=>budget m n a+budget m n b)
      (growth_add (budget_growth m a) (budget_growth m b))
      (fun n X h j=>(bound_numEnv (run_bound m H n X h a) j).trans (by simp))
      (fun n X h j=>⟨(bound_strEnv (run_bound m H n X h b) j).1,
        (bound_strEnv (run_bound m H n X h b) j).2.trans (by dsimp; omega)⟩))
  | comp p a b c ha hb hc =>
    let L n := budget m n a+budget m n b+budget m n c
    exact VF.ofStr (compF ha.nums hb.strs hc.num p L
      (growth_add (growth_add (budget_growth m a) (budget_growth m b)) (budget_growth m c))
      (fun n X h j=>(bound_numEnv (run_bound m H n X h a) j).trans (by dsimp [L]; omega))
      (fun n X h j=>⟨(bound_strEnv (run_bound m H n X h b) j).1,
        (bound_strEnv (run_bound m H n X h b) j).2.trans (by dsimp [L]; omega)⟩)
      (fun n X h=>(bound_getN (run_bound m H n X h c)).trans (by dsimp [L]; omega)))
  | primePrefix a b ha hb =>
    exact VF.ofStr (prefixWordF hm ha.num hb.str _ (budget_growth m a) (fun n X h=>bound_getN (run_bound m H n X h a)))
  | nativePrefix E a b ha hb =>
    exact VF.ofStr (nativeWordF E ha.num hb.str _ _ (budget_growth m a) (budget_growth m b)
      (fun n X h=>bound_getN (run_bound m H n X h a))
      (fun n X h=>bound_getS (run_bound m H n X h b)))

#print axioms run_bound
#print axioms budget_growth
#print axioms programCompiler
end
end ATG.GuardedResourcePrograms
