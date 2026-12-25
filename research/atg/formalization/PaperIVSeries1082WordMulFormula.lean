import PaperIVSeries1082WordMul
namespace ATG.PaperIVSeries1082.Word
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

def insertAdd (k x y z c : E) : P := fun d =>
  subBound (fun j => (if j=0 then k else if j=1 then x else if j=2 then y else if j=3 then z else c) d) id addFormula

/-- Use a word of width 2k; the x,y inputs occupy only their low k
positions; accBase, partialBase, carryBase designate rectangular row blocks. -/
def mulRowsF (k x y a p c : E) : P :=
  let w := add k k
  and (all w fun j=>imp (lt j w) (not (bitF w a j)))
    (all k fun i=>imp (lt i k)
      (and
        (all w fun j=>imp (lt j w)
          (iff (bitF w (add p i) j)
            (and (bitF w y i)
              (existsN k fun h=>and (lt h k) (and (eq (add i h) j) (bitF w x h))))))
        (insertAdd w (add a i) (add p i) (add a (succ i)) (add c i))))

def mulFormula : Formula := mulRowsF (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) 0
def mulEnv (k x y a p c : Nat) : NEnv listModel :=
  fun i=>if i=0 then k else if i=1 then x else if i=2 then y else if i=3 then a else if i=4 then p else c

def MulRowsLocal (k x y a p c : Nat) (W : List Bool) : Prop :=
  let w:=2*k
  (∀ j<w,readRow w a W j=false) ∧
  ∀ i<k,(∀ j<w,readRow w (p+i) W j=partialRow k i (readRow w x W) (readRow w y W) j) ∧
    readRow w (c+i) W 0=false ∧ readRow w (c+i) W w=false ∧
    AddLocal w (readRow w (a+i) W) (readRow w (p+i) W) (readRow w (a+(i+1)) W) (readRow w (c+i) W)

theorem partial_bool_iff (k i j : Nat) (x y : Nat→Bool) :
    partialRow k i x y j=true ↔ y i=true ∧ ∃ h<k,i+h=j ∧ x h=true := by
  unfold partialRow shifted padded
  simp only [Bool.and_eq_true]
  by_cases hi:i≤j
  · rw [if_pos hi]
    by_cases hj:j-i<k
    · rw [if_pos hj]
      constructor
      · rintro ⟨h,hh⟩; exact ⟨h,j-i,hj,by omega,hh⟩
      · rintro ⟨h,u,hu,he,hx⟩
        exact ⟨h,by rwa [show j-i=u by omega]⟩
    · rw [if_neg hj]
      constructor
      · simp
      · rintro ⟨_,u,hu,he,_⟩; omega
  · rw [if_neg hi]
    constructor
    · simp
    · rintro ⟨_,u,hu,he,_⟩; omega

theorem mul_formula_exact (k x y a p c : Nat) (W : List Bool) :
    Eval listModel (mulEnv k x y a p c) (fun _=>W) mulFormula ↔
      MulRowsLocal k x y a p c W := by
  simp only [mulFormula,mulRowsF,MulRowsLocal,bitF,iff,imp,PaperI.NativeFormula.and,
    PaperI.NativeFormula.not,bit,eq,lt,free,succ,zero,one,mul,add,all,existsN,
    Eval,evalTerm,mulEnv,listModel,push,insertAdd,if_true,if_false,
    Nat.reduceAdd,Nat.succ_eq_add_one]
  simp only [Nat.reduceSub,show 1≠0 by decide,show 2≠0 by decide,show 3≠0 by decide,
    show 4≠0 by decide,show 5≠0 by decide,show 2≠1 by decide,show 3≠1 by decide,
    show 4≠1 by decide,show 5≠1 by decide,show 3≠2 by decide,show 4≠2 by decide,
    show 5≠2 by decide,show 4≠3 by decide,show 5≠3 by decide,show 5≠4 by decide,
    if_true,if_false,sub_self]
  -- Normalize the inserted local-adder environment by the checked
  -- capture-avoiding substitution semantics rather than re-prove it.
  simp only [eval_subBound,subNEnv,subSEnv,Function.comp_def]
  try simp only [evalTerm,listModel,push,mulEnv,Nat.reduceAdd,Nat.reduceSub,if_true,if_false]
  try simp only [show k+k=2*k by omega]
  have henv (i : Nat) :
      subNEnv listModel (push i (mulEnv k x y a p c)) (fun _=>W)
        (fun j => (if j=0 then add (free 0) (free 0)
          else if j=1 then add (free 3) (fun e=>.var (e-1))
          else if j=2 then add (free 4) (fun e=>.var (e-1))
          else if j=3 then add (free 3) (succ (fun e=>.var (e-1)))
          else add (free 5) (fun e=>.var (e-1))) 1) =
      numEnv (2*k) (a+i) (p+i) (a+(i+1)) (c+i) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> by_cases h2:j=2 <;> by_cases h3:j=3 <;>
      simp [subNEnv,push,mulEnv,numEnv,add,succ,one,free,evalTerm,listModel,h0,h1,h2,h3] <;> omega
  change ((∀ j≤k+k,j≤k+k ∧ j≠k+k → ¬readRow (k+k) a W j=true) ∧
    ∀ i≤k,i≤k ∧ i≠k →
      (∀ j≤k+k,j≤k+k ∧ j≠k+k →
        ((readRow (k+k) (p+i) W j=true → readRow (k+k) y W i=true ∧
          ∃ h≤k,(h≤k ∧ h≠k) ∧ i+h=j ∧ readRow (k+k) x W h=true) ∧
          ((readRow (k+k) y W i=true ∧ ∃ h≤k,(h≤k ∧ h≠k) ∧ i+h=j ∧
            readRow (k+k) x W h=true) → readRow (k+k) (p+i) W j=true))) ∧
      Eval listModel (subNEnv listModel (push i (mulEnv k x y a p c)) (fun _=>W)
        (fun j => (if j=0 then add (free 0) (free 0)
          else if j=1 then add (free 3) (fun e=>.var (e-1))
          else if j=2 then add (free 4) (fun e=>.var (e-1))
          else if j=3 then add (free 3) (succ (fun e=>.var (e-1)))
          else add (free 5) (fun e=>.var (e-1))) 1)) (fun _=>W) addFormula) ↔ _
  simp_rw [henv,add_formula_exact]
  change ((∀ j≤k+k,j≤k+k ∧ j≠k+k → ¬readRow (k+k) a W j=true) ∧
    ∀ i≤k,i≤k ∧ i≠k →
      (∀ j≤k+k,j≤k+k ∧ j≠k+k →
        ((readRow (k+k) (p+i) W j=true → readRow (k+k) y W i=true ∧
          ∃ h≤k,(h≤k ∧ h≠k) ∧ i+h=j ∧ readRow (k+k) x W h=true) ∧
          ((readRow (k+k) y W i=true ∧ ∃ h≤k,(h≤k ∧ h≠k) ∧ i+h=j ∧
            readRow (k+k) x W h=true) → readRow (k+k) (p+i) W j=true))) ∧
      readRow (2*k) (c+i) W 0=false ∧ readRow (2*k) (c+i) W (2*k)=false ∧
      AddLocal (2*k) (readRow (2*k) (a+i) W) (readRow (2*k) (p+i) W)
        (readRow (2*k) (a+(i+1)) W) (readRow (2*k) (c+i) W)) ↔ _
  rw [show k+k=2*k by omega]
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨fun j hj=>by have hh:=h0 j hj.le ⟨hj.le,hj.ne⟩; cases hr:readRow (2*k) a W j <;> simp_all,?_⟩
    intro i hi
    obtain ⟨hp,hc⟩:=h i hi.le ⟨hi.le,hi.ne⟩
    refine ⟨?_,hc⟩
    intro j hj
    apply (bool_eq_iff _ _).mp
    rw [partial_bool_iff]
    obtain ⟨h1,h2⟩:=hp j hj.le ⟨hj.le,hj.ne⟩
    constructor
    · intro hh
      obtain ⟨hy,u,_,hu,he,hx⟩:=h1 hh
      exact ⟨hy,u,by omega,he,hx⟩
    · rintro ⟨hy,u,hu,he,hx⟩
      exact h2 ⟨hy,u,hu.le,⟨hu.le,hu.ne⟩,he,hx⟩
  · rintro ⟨h0,h⟩
    refine ⟨fun j _ hj=>by rw [h0 j (by omega)]; decide,?_⟩
    intro i _ hi
    obtain ⟨hp,hc⟩:=h i (by omega)
    refine ⟨?_,hc⟩
    intro j _ hj
    have he := (bool_eq_iff _ _).mpr (hp j (by omega))
    rw [partial_bool_iff] at he
    constructor
    · intro h
      obtain ⟨hy,u,hu,he,hx⟩:=he.mp h
      exact ⟨hy,u,hu.le,⟨hu.le,hu.ne⟩,he,hx⟩
    · rintro ⟨hy,u,_,hu,he',hx⟩
      exact he.mpr ⟨hy,u,by omega,he',hx⟩


#print axioms partial_bool_iff
#print axioms mul_formula_exact
end ATG.PaperIVSeries1082.Word
