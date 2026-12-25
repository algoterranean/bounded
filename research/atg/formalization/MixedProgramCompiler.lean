import MixedFormulaFamilies
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ATG.MixedGateCompiler
open ATG.CoordinateResourcePrograms ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.BoundedFormulaCircuit ATG.BoundedCircuitComposition ATG.BoundedSelectorEval ATG.TwoSorted
noncomputable section

structure VF (m : Nat) (V : Nat→List Bool→Value) where
  num : Family m (fun n X w=>w=getN (V n X))
  str : Family m (fun n X w=>rawBit w (getS (V n X)))
  nums : NumF m (fun n X j=>numEnv (V n X) j)
  strs : StrF m (fun n X j=>strEnv (V n X) j)

def VF.ofNum {m : Nat} {f : Nat→List Bool→Nat} (F : Family m (fun n X w=>w=f n X)) :
    VF m (fun n X=>Value.num (f n X)) :=
  ⟨F,(Family.static (fun _ (_ : Nat)=>False)).congr (by intro n X h w; simp [getS,rawBit]),
   (Family.static (fun _ (q : Nat×Nat)=>q.2=0)).congr (by intro n X h q; simp [numEnv,getNS]),
   (Family.static (fun _ (_ : Nat×Nat)=>False)).congr (by intro n X h q; simp [strEnv,getSS,rawBit])⟩

def VF.ofStr {m : Nat} {f : Nat→List Bool→List Bool} (F : Family m (fun n X w=>rawBit w (f n X))) :
    VF m (fun n X=>Value.str (f n X)) :=
  ⟨(Family.static (fun _ (q : Nat)=>q=0)).congr (by intro n X h q; simp [getN]),
   F,(Family.static (fun _ (q : Nat×Nat)=>q.2=0)).congr (by intro n X h q; simp [numEnv,getNS]),
   (Family.static (fun _ (_ : Nat×Nat)=>False)).congr (by intro n X h q; simp [strEnv,getSS,rawBit])⟩

def VF.ofNums {m : Nat} {f : Nat→List Bool→List Nat} (F : NumF m (fun n X j=>(f n X).getD j 0)) :
    VF m (fun n X=>Value.nums (f n X)) :=
  ⟨(Family.static (fun _ (q : Nat)=>q=0)).congr (by intro n X h q; simp [getN]),
   (Family.static (fun _ (_ : Nat)=>False)).congr (by intro n X h w; simp [getS,rawBit]),
   F,(Family.static (fun _ (_ : Nat×Nat)=>False)).congr (by intro n X h q; simp [strEnv,getSS,rawBit])⟩

def VF.ofStrs {m : Nat} {f : Nat→List Bool→List (List Bool)} (F : StrF m (fun n X j=>(f n X).getD j [])) :
    VF m (fun n X=>Value.strs (f n X)) :=
  ⟨(Family.static (fun _ (q : Nat)=>q=0)).congr (by intro n X h q; simp [getN]),
   (Family.static (fun _ (_ : Nat)=>False)).congr (by intro n X h w; simp [getS,rawBit]),
   (Family.static (fun _ (q : Nat×Nat)=>q.2=0)).congr (by intro n X h q; simp [numEnv,getNS]),F⟩

def numBinary {m : Nat} {f g : Nat→List Bool→Nat}
    (F : Family m (fun n X a=>a=f n X)) (G : Family m (fun n X b=>b=g n X))
    (A B : Nat→Nat) (hA : Growth A) (hB : Growth B)
    (ha : ∀ n X,X.length≤n+2→f n X≤A n) (hb : ∀ n X,X.length≤n+2→g n X≤B n)
    (op : Nat→Nat→Nat) :
    Family m (fun n X w=>w=op (f n X) (g n X)) := by
  let H := (F.reindex (fun _ (z : (Nat×Nat)×Nat)=>z.1.2)).both (G.reindex (fun _ (z : (Nat×Nat)×Nat)=>z.2))
  let K := H.both (Family.static (fun _ (z : (Nat×Nat)×Nat)=>z.1.1=op z.1.2 z.2))
  let R := (K.any (fun n=>B n+1) (growth_add hB (growth_const 1))).any (fun n=>A n+1) (growth_add hA (growth_const 1))
  apply R.congr
  intro n X hx w
  change (∃ a<A n+1, ∃ b<B n+1, (a=f n X∧b=g n X)∧w=op a b)↔_
  constructor
  · rintro ⟨a,ha,b,hb,⟨rfl,rfl⟩,he⟩; exact he
  · intro he
    exact ⟨f n X,by have := ha n X hx; omega,g n X,by have := hb n X hx; omega,⟨rfl,rfl⟩,he⟩

def lengthF {m : Nat} {f : Nat→List Bool→List Bool}
    (F : Family m (fun n X w=>rawBit w (f n X)))
    (L : Nat→Nat) (hL : Growth L)
    (hf : ∀ n X,X.length≤n+2→Canon (f n X)∧(f n X).length≤L n) :
    Family m (fun n X w=>w=(f n X).length) := by
  let R := F.reindex (fun _ (q : Nat×Nat)=>q.2)
  refine R.compose (fun n w=>if w≤L n then lengthGate (L n) 0 w else .const false)
    3 (fun n=>L n+2) (growth_add hL (growth_const 2)) ?_ ?_ ?_
  · intro n w
    by_cases hw : w≤L n
    · simpa [hw] using lengthGate_depth (L n) 0 w
    · simp [hw,boundedDepth]
  · intro n w
    by_cases hw : w≤L n
    · simp only [hw,if_true]
      exact lengthGate_fan _ _ _ _ (by omega) (by omega)
    · simp [hw,ATG.BoundedFormulaCircuit.fanBound]
  · intro n X hx w
    by_cases hw : w≤L n
    · simp only [hw,if_true]
      change ATG.BoundedFormulaCircuit.holds (bits (fun _=>f n X)) _ ↔ _
      exact lengthGate_correct _ _ _ _ (hf n X hx).1 (hf n X hx).2 hw
    · simp only [hw,if_false,ATG.BoundedFormulaCircuit.holds,Bool.false_eq_true]
      have h := (hf n X hx).2
      constructor
      · exact False.elim
      · intro h'; omega

def consNumF {m : Nat} {f : Nat→List Bool→Nat} {g : Nat→List Bool→List Nat}
    (F : Family m (fun n X w=>w=f n X)) (G : NumF m (fun n X j=>(g n X).getD j 0)) :
    NumF m (fun n X j=>(f n X::g n X).getD j 0) := by
  apply (Family.choose (fun _ (q : Nat×Nat)=>decide (q.1=0))
    (F.reindex (fun _ (q : Nat×Nat)=>q.2)) (G.reindex (fun _ (q : Nat×Nat)=>(q.1-1,q.2)))).congr
  intro n X hx q
  obtain ⟨j,w⟩ := q
  cases j <;> simp [List.getD_eq_getElem?_getD]

def consStrF {m : Nat} {f : Nat→List Bool→List Bool} {g : Nat→List Bool→List (List Bool)}
    (F : Family m (fun n X w=>rawBit w (f n X))) (G : StrF m (fun n X j=>(g n X).getD j [])) :
    StrF m (fun n X j=>(f n X::g n X).getD j []) := by
  apply (Family.choose (fun _ (q : Nat×Nat)=>decide (q.1=0))
    (F.reindex (fun _ (q : Nat×Nat)=>q.2)) (G.reindex (fun _ (q : Nat×Nat)=>(q.1-1,q.2)))).congr
  intro n X hx q
  obtain ⟨j,w⟩ := q
  cases j <;> simp [List.getD_eq_getElem?_getD]

end
end ATG.MixedGateCompiler

namespace ATG.MixedGateCompiler
open scoped BigOperators
open ATG.CoordinateResourcePrograms ATG.CanonicalStrings ATG.NonstandardStrings
open ATGPaperIIIModTheory ATGPaperIIIModSyntax
noncomputable section

def ones (X : List Bool) (r : Nat) : Nat :=
  ∑ j : Fin r, ATGPaperIIITrace.bitNat (X.getD j.val false)

theorem ones_succ (X : List Bool) (r : Nat) :
    ones X (r+1)=ones X r+ATGPaperIIITrace.bitNat (X.getD r false) := by
  simp [ones,Fin.sum_univ_castSucc]

theorem residue_ones (m : Nat) (X : List Bool) (r : Nat) :
    residueValue m X r=ones X r%m := by
  induction r with
  | zero => simp [residueValue,ones]
  | succ r ih =>
    rw [residueValue,ih,ones_succ,Nat.add_mod]
    simp [Nat.add_mod]

theorem ones_filter (X : List Bool) (r : Nat) :
    ones X r = (by classical exact (Finset.univ.filter (fun j : Fin r=>rawBit j.val X)).card) := by
  classical
  unfold ones
  calc
    (∑ j : Fin r, ATGPaperIIITrace.bitNat (X.getD j.val false)) =
        ∑ j : Fin r, if rawBit j.val X then (1:Nat) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold ATGPaperIIITrace.bitNat rawBit
      rw [List.getD_eq_getElem?_getD]
      cases X[j.val]? <;> simp
    _ = _ := by simpa using (Finset.sum_boole (R:=Nat) (fun j : Fin r=>rawBit j.val X) Finset.univ)

theorem primeWord_bit_exact (m r w : Nat) (hm : 0<m) (X : List Bool) :
    rawBit w (primeWord m r X) ↔
      w=(r+1)*m ∨ (w<(r+1)*m ∧ ones X (w/m)%m=w%m) := by
  unfold primeWord
  rw [dif_pos hm]
  by_cases h : w=(r+1)*m
  · subst w
    simp only [true_or,iff_true]
    exact rowWord_marker _
  by_cases hl : w<(r+1)*m
  · have hi : w/m<r+1 := (Nat.div_lt_iff_lt_mul hm).mpr hl
    have hz := Nat.mod_lt w hm
    have he : w/m*m+w%m=w := by
      rw [Nat.add_comm,Nat.mul_comm,Nat.mod_add_div]
    have hh := rowWord_bit (concretePrefix m r X hm) hm ⟨w/m,hi⟩ (w%m) hz
    change PaperI.NativeFormula.bitAt (rowWord (concretePrefix m r X hm)) w ↔ _
    change PaperI.NativeFormula.bitAt _ (w/m*m+w%m) ↔ _ at hh
    rw [he] at hh
    change PaperI.NativeFormula.bitAt _ w ↔ residueValue m X (w/m)=w%m at hh
    rw [residue_ones] at hh
    simpa [h,hl] using hh
  · constructor
    · intro hbit
      have hh := rawBit_lt hbit
      rw [rowWord_shape] at hh
      exfalso; omega
    · intro hh; exact (hh.elim h (fun h'=>hl h'.1)).elim

/-- Actual modular gate on the required prefix, guarded by a polynomial
query bound and using prior string bit gates. -/
def prefixResidueF {m : Nat} {f : Nat→List Bool→List Bool}
    (F : Family m (fun n X w=>rawBit w (f n X))) (L : Nat→Nat) (hL : Growth L) :
    Family m (fun n X w=>w≤L n ∧ ones (f n X) (w/m)%m=w%m) := by
  classical
  exact {
    gate n w := if w≤L n then .mod (w%m) (w/m) (fun j=>F.gate n j.val) else .const false
    D := F.D+1
    fan n := L n+F.fan n
    growth := growth_add hL F.growth
    depth_ok := fun n w=>by
      by_cases h : w≤L n
      · simp only [h,if_true]; exact fun i=>F.depth_ok n _
      · simp [h,depthBound]
    fan_ok := fun n w=>by
      by_cases h : w≤L n
      · simp only [h,if_true]
        exact ⟨(Nat.div_le_self w m).trans (by omega),fun i=>fan_mono (by omega) _ (F.fan_ok n _)⟩
      · simp [h,fanBound]
    correct := fun n X hx w=>by
      by_cases h : w≤L n
      · simp only [h,if_true,true_and,holds]
        have he : (Finset.univ.filter (fun i : Fin (w/m)=>holds m (inputBits X) (F.gate n i.val))) =
            Finset.univ.filter (fun i : Fin (w/m)=>rawBit i.val (f n X)) := by
          ext i
          simp [F.correct n X hx i.val]
        rw [he,ones_filter]
      · simp [h,holds]
  }

def prefixWordF {m : Nat} (hm : 0<m) {r : Nat→List Bool→Nat} {f : Nat→List Bool→List Bool}
    (A : Family m (fun n X w=>w=r n X)) (B : Family m (fun n X w=>rawBit w (f n X)))
    (L : Nat→Nat) (hL : Growth L) (hr : ∀ n X,X.length ≤ n + 2 → r n X ≤ L n) :
    Family m (fun n X w=>rawBit w (primeWord m (r n X) (f n X))) := by
  let W n := (L n+1)*m+1
  have hW : Growth W := growth_add (growth_mul (growth_add hL (growth_const 1)) (growth_const m)) (growth_const 1)
  let M := prefixResidueF B W hW
  let R := (A.reindex (fun _ (q : Nat×Nat)=>q.2)).both
    (Family.choose (fun _ (q : Nat×Nat)=>decide (q.1=(q.2+1)*m))
      (Family.static (fun _ (_:Nat×Nat)=>True))
      ((Family.static (fun _ (q : Nat×Nat)=>q.1<(q.2+1)*m)).both (M.reindex (fun _ (q : Nat×Nat)=>q.1))))
  let F := R.any (fun n=>L n+1) (growth_add hL (growth_const 1))
  apply F.congr
  intro n X hx w
  change (∃ a<L n+1,a=r n X ∧
      (if decide (w=(a+1)*m) then True else w<(a+1)*m ∧ (w≤W n ∧ ones (f n X) (w/m)%m=w%m)))↔_
  rw [primeWord_bit_exact m _ _ hm]
  constructor
  · rintro ⟨a,ha,rfl,h⟩
    by_cases he : w=(r n X+1)*m
    · exact Or.inl he
    · simp only [he,decide_false,Bool.false_eq_true,if_false] at h
      exact Or.inr ⟨h.1,h.2.2⟩
  · intro h
    refine ⟨r n X,by have := hr n X hx; omega,rfl,?_⟩
    by_cases he : w=(r n X+1)*m
    · simp [he]
    · simp only [he,decide_false,Bool.false_eq_true,if_false]
      rcases h with h | h
      · contradiction
      · have hh := Nat.mul_le_mul_right m (Nat.add_le_add_right (hr n X hx) 1)
        exact ⟨h.1,by dsimp [W]; omega,h.2⟩

def programCompiler (m : Nat) (hm : 0<m) (t : Program) : VF m (fun n X=>run m n X t) := by
  induction t with
  | base => exact VF.ofNum (Family.static (fun n w=>w=n+2))
  | input => exact VF.ofStr ((Family.input m).congr (by intro n X hx w; exact (trim_bit X w).symm))
  | empty => exact VF.ofStr ((Family.static (fun _ (_:Nat)=>False)).congr (by intro n X hx w; simp [rawBit]))
  | zero => exact VF.ofNum (Family.static (fun _ w=>w=0))
  | one => exact VF.ofNum (Family.static (fun _ w=>w=1))
  | nilN => exact VF.ofNums ((Family.static (fun _ (q:Nat×Nat)=>q.2=0)).congr (by intro n X hx q; simp))
  | nilS => exact VF.ofStrs ((Family.static (fun _ (_:Nat×Nat)=>False)).congr (by intro n X hx q; simp [rawBit]))
  | add a b ha hb =>
    exact VF.ofNum (numBinary ha.num hb.num (fun n=>budget m n a) (fun n=>budget m n b)
      (budget_growth m a) (budget_growth m b) (fun n X h=>bound_getN (run_bound m n X h a))
      (fun n X h=>bound_getN (run_bound m n X h b)) Nat.add)
  | mul a b ha hb =>
    exact VF.ofNum (numBinary ha.num hb.num (fun n=>budget m n a) (fun n=>budget m n b)
      (budget_growth m a) (budget_growth m b) (fun n X h=>bound_getN (run_bound m n X h a))
      (fun n X h=>bound_getN (run_bound m n X h b)) Nat.mul)
  | len a ha =>
    exact VF.ofNum (lengthF ha.str _ (budget_growth m a) (fun n X h=>bound_getS (run_bound m n X h a)))
  | consN a b ha hb => exact VF.ofNums (consNumF ha.num hb.nums)
  | consS a b ha hb => exact VF.ofStrs (consStrF ha.str hb.strs)
  | select t p a b ha hb =>
    exact VF.ofNum (selectF ha.nums hb.strs t p (fun n=>budget m n a+budget m n b)
      (growth_add (budget_growth m a) (budget_growth m b))
      (fun n X h j=>(bound_numEnv (run_bound m n X h a) j).trans (by simp))
      (fun n X h j=>⟨(bound_strEnv (run_bound m n X h b) j).1,
        (bound_strEnv (run_bound m n X h b) j).2.trans (by dsimp; omega)⟩))
  | comp p a b c ha hb hc =>
    let L n := budget m n a+budget m n b+budget m n c
    exact VF.ofStr (compF ha.nums hb.strs hc.num p L
      (growth_add (growth_add (budget_growth m a) (budget_growth m b)) (budget_growth m c))
      (fun n X h j=>(bound_numEnv (run_bound m n X h a) j).trans (by dsimp [L]; omega))
      (fun n X h j=>⟨(bound_strEnv (run_bound m n X h b) j).1,
        (bound_strEnv (run_bound m n X h b) j).2.trans (by dsimp [L]; omega)⟩)
      (fun n X h=>(bound_getN (run_bound m n X h c)).trans (by dsimp [L]; omega)))
  | primePrefix a b ha hb =>
    exact VF.ofStr (prefixWordF hm ha.num hb.str _ (budget_growth m a) (fun n X h=>bound_getN (run_bound m n X h a)))

#print axioms ones_succ
#print axioms residue_ones
#print axioms ones_filter
#print axioms primeWord_bit_exact
#print axioms programCompiler
end
end ATG.MixedGateCompiler
