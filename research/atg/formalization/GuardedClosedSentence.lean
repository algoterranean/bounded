import GuardedDivisorSpectra

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- A conservative syntactic scope bound, counting both sorts. -/
def termScopeBound : NTerm→Nat
  | .var i | .length i => i+1
  | .zero | .one => 0
  | .add a b | .mul a b => max (termScopeBound a) (termScopeBound b)

def boundedScopeBound : Formula→Nat
  | .truth | .falsum => 0
  | .eq a b | .le a b => max (termScopeBound a) (termScopeBound b)
  | .strEq i j => max (i+1) (j+1)
  | .bit a j => max (termScopeBound a) (j+1)
  | .not p => boundedScopeBound p
  | .and p q | .or p q | .implies p q => max (boundedScopeBound p) (boundedScopeBound q)
  | .allLE t p | .someLE t p => max (termScopeBound t) (boundedScopeBound p)

def fullScopeBound : FullFormula→Nat
  | .bounded p => boundedScopeBound p
  | .truth | .falsum => 0
  | .and p q | .or p q | .implies p q => max (fullScopeBound p) (fullScopeBound q)
  | .not p | .allN p | .someN p | .allS p | .someS p => fullScopeBound p

def fullScoped (n s : Nat) : FullFormula→Prop
  | .bounded p => formulaScoped n s p
  | .truth | .falsum => True
  | .and p q | .or p q | .implies p q => fullScoped n s p ∧ fullScoped n s q
  | .not p => fullScoped n s p
  | .allN p | .someN p => fullScoped (n+1) s p
  | .allS p | .someS p => fullScoped n (s+1) p

theorem term_scope_checked (t : NTerm) {n s : Nat}
    (hn : termScopeBound t≤n) (hs : termScopeBound t≤s) : termScoped n s t := by
  induction t with
  | var i => exact hn
  | length i => exact hs
  | zero | one => trivial
  | add a b iha ihb | mul a b iha ihb =>
    exact ⟨iha ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hs),
      ihb ((le_max_right _ _).trans hn) ((le_max_right _ _).trans hs)⟩

theorem bounded_scope_checked (p : Formula) {n s : Nat}
    (hn : boundedScopeBound p≤n) (hs : boundedScopeBound p≤s) : formulaScoped n s p := by
  induction p generalizing n s with
  | truth | falsum => trivial
  | eq a b | le a b =>
    exact ⟨term_scope_checked a ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hs),
      term_scope_checked b ((le_max_right _ _).trans hn) ((le_max_right _ _).trans hs)⟩
  | strEq i j => exact ⟨(le_max_left _ _).trans hs,(le_max_right _ _).trans hs⟩
  | bit a j => exact ⟨term_scope_checked a ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hs),(le_max_right _ _).trans hs⟩
  | not p ih => exact ih hn hs
  | and p q ihp ihq | or p q ihp ihq | implies p q ihp ihq =>
    exact ⟨ihp ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hs),
      ihq ((le_max_right _ _).trans hn) ((le_max_right _ _).trans hs)⟩
  | allLE t p ih | someLE t p ih =>
    exact ⟨term_scope_checked t ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hs),
      ih ((le_max_right _ _).trans (hn.trans (Nat.le_succ _))) ((le_max_right _ _).trans hs)⟩

theorem full_scope_checked (p : FullFormula) {n s : Nat}
    (hn : fullScopeBound p≤n) (hs : fullScopeBound p≤s) : fullScoped n s p := by
  induction p generalizing n s with
  | bounded p => exact bounded_scope_checked p hn hs
  | truth | falsum => trivial
  | and p q ihp ihq | or p q ihp ihq | implies p q ihp ihq =>
    exact ⟨ihp ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hs),
      ihq ((le_max_right _ _).trans hn) ((le_max_right _ _).trans hs)⟩
  | not p ih => exact ih hn hs
  | allN p ih | someN p ih => exact ih (hn.trans (Nat.le_succ _)) hs
  | allS p ih | someS p ih => exact ih hn (hs.trans (Nat.le_succ _))

theorem full_local (M : Model) (p : FullFormula) {k l : Nat}
    (h : fullScoped k l p) {n n' : NEnv M} {s s' : SEnv M}
    (hn : Agree k n n') (hs : Agree l s s') : Holds M n s p ↔ Holds M n' s' p := by
  induction p generalizing k l n n' s s' with
  | bounded p => exact formula_local p h hn hs
  | truth | falsum => rfl
  | and p q ihp ihq | or p q ihp ihq | implies p q ihp ihq =>
    simp only [Holds,ihp h.1 hn hs,ihq h.2 hn hs]
  | not p ih => simp only [Holds,ih h hn hs]
  | allN p ih => exact forall_congr' (fun x=>ih h (agree_push hn x) hs)
  | someN p ih => exact exists_congr (fun x=>ih h (agree_push hn x) hs)
  | allS p ih => exact forall_congr' (fun x=>ih h hn (agree_push hs x))
  | someS p ih => exact exists_congr (fun x=>ih h hn (agree_push hs x))

def closeN : Nat→FullFormula→FullFormula
  | 0,p=>p
  | k+1,p=>.allN (closeN k p)
def closeS : Nat→FullFormula→FullFormula
  | 0,p=>p
  | k+1,p=>.allS (closeS k p)

def universalClose (p : FullFormula) : FullFormula :=
  closeN (fullScopeBound p) (closeS (fullScopeBound p) p)

theorem closeN_scope (k n s : Nat) (p : FullFormula)
    (h : fullScoped (n+k) s p) : fullScoped n s (closeN k p) := by
  induction k generalizing n with
  | zero=>exact h
  | succ k ih=>
    change fullScoped (n+1) s (closeN k p)
    exact ih (n+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
theorem closeS_scope (k n s : Nat) (p : FullFormula)
    (h : fullScoped n (s+k) p) : fullScoped n s (closeS k p) := by
  induction k generalizing s with
  | zero=>exact h
  | succ k ih=>
    change fullScoped n (s+1) (closeS k p)
    exact ih (s+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)

theorem universalClose_closed (p : FullFormula) : fullScoped 0 0 (universalClose p) := by
  unfold universalClose
  apply closeN_scope
  simp only [Nat.zero_add]
  apply closeS_scope
  simp only [Nat.zero_add]
  exact full_scope_checked p le_rfl le_rfl

def mergeEnv {α : Type u} (k : Nat) (target root : Nat→α) : Nat→α :=
  fun i => if i<k then target i else root (i-k)

theorem mergeEnv_zero {α : Type u} (target root : Nat→α) : mergeEnv 0 target root=root := by
  funext i
  simp [mergeEnv]

theorem mergeEnv_succ {α : Type u} (k : Nat) (target root : Nat→α) :
    mergeEnv k target (push (target k) root)=mergeEnv (k+1) target root := by
  funext i
  unfold mergeEnv
  by_cases hi : i<k
  · simp [hi,show i<k+1 by omega]
  · by_cases he : i=k
    · subst i
      simp [push]
    · have hh : k < i := by omega
      have heq : i-k=(i-(k+1))+1 := by omega
      simp [hi,show ¬i<k+1 by omega,heq,push]

theorem mergeEnv_agree {α : Type u} (k : Nat) (target root : Nat→α) :
    Agree k (mergeEnv k target root) target := by
  intro i hi
  simp [mergeEnv,hi]

theorem closeN_elim (M : Model) (k : Nat) (p : FullFormula) (n n' : NEnv M) (s : SEnv M)
    (h : Holds M n s (closeN k p)) : Holds M (mergeEnv k n' n) s p := by
  induction k generalizing n with
  | zero=>simpa [mergeEnv_zero] using h
  | succ k ih=>
    have hh := ih (push (n' k) n) (h (n' k))
    rw [mergeEnv_succ] at hh
    exact hh
theorem closeS_elim (M : Model) (k : Nat) (p : FullFormula) (n : NEnv M) (s s' : SEnv M)
    (h : Holds M n s (closeS k p)) : Holds M n (mergeEnv k s' s) p := by
  induction k generalizing s with
  | zero=>simpa [mergeEnv_zero] using h
  | succ k ih=>
    have hh := ih (push (s' k) s) (h (s' k))
    rw [mergeEnv_succ] at hh
    exact hh

/-- A universal closure holding in one environment entails its body in
    EVERY environment, not only the particular prior choice. -/
theorem universalClose_elim (M : Model) (p : FullFormula) (n n' : NEnv M) (s s' : SEnv M)
    (h : Holds M n s (universalClose p)) : Holds M n' s' p := by
  let k := fullScopeBound p
  have hN := closeN_elim M k (closeS k p) n n' s h
  have hS := closeS_elim M k p (mergeEnv k n' n) s s' hN
  exact (full_local M p (full_scope_checked p (n:=k) (s:=k) le_rfl le_rfl)
    (mergeEnv_agree k n' n) (mergeEnv_agree k s' s)).mp hS

theorem closeN_provable {T : Theory} (k : Nat) (p : FullFormula)
    (h : Provable T p) : Provable T (closeN k p) := by
  induction k with
  | zero=>exact h
  | succ k ih=> exact .allNI ih
theorem closeS_provable {T : Theory} (k : Nat) (p : FullFormula)
    (h : Provable T p) : Provable T (closeS k p) := by
  induction k with
  | zero=>exact h
  | succ k ih=> exact .allSI ih

theorem universalClose_provable {T : Theory} (p : FullFormula) (h : Provable T p) :
    Provable T (universalClose p) :=
  closeN_provable _ _ (closeS_provable _ _ h)

theorem universalClose_countermodel {T : Theory} (M : Model) (hM : Satisfies M T)
    (n : NEnv M) (s : SEnv M) (p : FullFormula) (hh : ¬Holds M n s p) :
    ¬Provable T (universalClose p) := by
  apply countermodel_nonproof M hM n s
  intro hp
  exact hh (universalClose_elim M p n n s s hp)

#print axioms term_scope_checked
#print axioms bounded_scope_checked
#print axioms full_scope_checked
#print axioms full_local
#print axioms closeN_scope
#print axioms closeS_scope
#print axioms universalClose_closed
#print axioms mergeEnv_succ
#print axioms closeN_elim
#print axioms closeS_elim
#print axioms universalClose_elim
#print axioms universalClose_provable
#print axioms universalClose_countermodel
end
end ATG.GuardedResourcePrograms
