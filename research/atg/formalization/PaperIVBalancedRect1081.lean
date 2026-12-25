import PaperIVBalancedRows1079

/-! Uniform rectangular copy layout avoiding the need for variable-size
incidence counting in weak arithmetic. Row 0 is the original root vector;
each of m further rows contains a copy of every root coordinate, including
unused coordinates. Consecutive-row equality paths need no list ranking.
The expanded source is still polynomial size in explicitly supplied m,r. -/
namespace ATG.PaperIVBalanced1081
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIINativeOnly
open PaperIVBalanced1079

def rectArea (r m : E) : E := mul (succ m) (succ r)
def rectAreaM (M : Model) (r m : M.Num) : M.Num := M.mul (suc M m) (suc M r)
def rectPos (r i j : E) : E := add (mul i (succ r)) j
def rectPosM (M : Model) (r i j : M.Num) : M.Num := M.add (M.mul i (suc M r)) j

def copyBit (u r m : E) : P :=
  or (eq u (rectArea r m))
    (existsN m fun i=>existsN r fun j=>and (eq u (rectPos r i j)) (bit j 1))

def rootBit (u r : E) : P := or (eq u (succ r)) (and (le u r) (bit u 1))

def RectLayout (M : Model) (r m : M.Num) (W : M.Str) : Prop :=
  M.le (M.length W) (suc M (rectAreaM M r m)) ∧
  M.bit (rectAreaM M r m) W ∧ M.bit M.zero W

def RectRel (M : Model) (r m : M.Num) (Z W : M.Str) : Prop :=
  ∀ i,M.le i m→∀ j,M.le j r→(M.bit (rectPosM M r i j) W ↔ M.bit j Z)

def RectCoherent (M : Model) (r m : M.Num) (W : M.Str) : Prop :=
  ∀ i,strict M i m→∀ j,M.le j r→
      (M.bit (rectPosM M r i j) W ↔ M.bit (rectPosM M r (suc M i) j) W)

theorem rect_layout_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s ((and (le (len 1) (succ (rectArea (free 0) (free 1))))
      (and (bit (rectArea (free 0) (free 1)) 1) (bit zero 1))) 0) ↔
      RectLayout M (n 0) (n 1) (s 1) := by
  simp [RectLayout,rectArea,rectAreaM,free,len,le,bit,PaperI.NativeFormula.and,
    add,mul,one,zero,succ,Eval,evalTerm,push,suc]

theorem buildRect (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) (hZ : VLayout M (n 0) (s 1)) :
    ∃ W,RectLayout M (n 0) (n 1) W ∧ RectRel M (n 0) (n 1) (s 1) W := by
  let F:=basic_facts M HV s
  let r:=n 0
  let m:=n 1
  let A:=rectAreaM M r m
  let b:=suc M A
  obtain ⟨W,hW,h⟩:=comprehension_of_satisfies M HV ((copyBit (free 0) (free 1) (free 2)) 0) n s b
  have he (u : M.Num) (hu : strict M u b) :
      M.bit u W ↔ u=A ∨ ∃ i,M.le i m ∧ ∃ j,M.le j r ∧
        u=rectPosM M r i j ∧ M.bit j (s 1) := by
    simpa only [copyBit,rectPos,rectPosM,rectArea,rectAreaM,suc,strict,r,m,A,b,free,all,existsN,
      bit,eq,le,PaperI.NativeFormula.and,PaperI.NativeFormula.or,add,mul,one,succ,numeral,zero,
      Eval,evalTerm,push,evalNatTerm_generic] using h u hu
  have hmark : M.bit A W :=
    (he _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  have hrel : RectRel M r m (s 1) W := by
    intro i hi j hj
    have hjD : strict M j (suc M r):=(F.B11 j r).mp hj
    have hA : strict M (rectPosM M r i j) A:=rect_inside_general F HV s i m j _ hi hjD
    rw [he _ (strict_le_trans F HV s _ _ _ hA (le_suc F _ _ (le_refl F _)))]
    constructor
    · rintro (hbad|⟨i',hi',j',hj',hh,hbit⟩)
      · exact False.elim (hA.2 hbad)
      · obtain ⟨hie,hje⟩:=rect_unique_general F HV s i i' j j' (suc M r) hjD ((F.B11 _ _).mp hj') hh
        rwa [←hje] at hbit
    · intro hbit; exact Or.inr ⟨i,hi,j,hj,rfl,hbit⟩
  have hchart:=hrel M.zero (F.B9 _) M.zero (F.B9 _)
  change M.bit (M.add (M.mul M.zero (suc M r)) M.zero) W ↔ M.bit M.zero (s 1) at hchart
  rw [zero_mul F HV s,zero_add F HV s] at hchart
  exact ⟨W,⟨hW,hmark,hchart.mpr hZ.2.2⟩,hrel⟩

theorem rectRel_coherent (M : Model) (HV : Satisfies M V0.Axiom) (r m : M.Num)
    (Z W : M.Str) (h : RectRel M r m Z W) : RectCoherent M r m W := by
  let F:=basic_facts M HV (fun _=>W)
  intro i hi j hj
  exact (h i hi.1 j hj).trans (h (suc M i) (suc_le_of_strict F i m hi) j hj).symm

def rowAgrees (r j i : E) : Formula :=
  (iff (bit (rectPos r i j) 1) (bit j 1)) 0

theorem coherence_from_path (M : Model) (HV : Satisfies M V0.Axiom) (r m : M.Num)
    (W : M.Str) (h : RectCoherent M r m W) :
    ∀ i,M.le i m→∀ j,M.le j r→
      (M.bit (rectPosM M r i j) W ↔ M.bit j W) := by
  let s : SEnv M:=fun _=>W
  let F:=basic_facts M HV s
  intro i hi j hj
  let n : NEnv M:=fun u=>if u=0 then r else j
  let p:=rowAgrees (free 1) (free 2) (free 0)
  have sem (t : M.Num) : Eval M (push t n) s p ↔
      (M.bit (rectPosM M r t j) W ↔ M.bit j W) := by
    simp only [p,rowAgrees,rectPos,rectPosM,iff,imp,bit,add,mul,succ,one,free,Eval,evalTerm,push,
      PaperI.NativeFormula.and,n,s,suc]
    simp only [if_true,if_false,Nat.one_ne_zero]
    exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  apply (sem i).mp
  apply bounded_induction F HV p n s i
  · apply (sem _).mpr
    simp [rectPosM,zero_mul F HV s,zero_add F HV s]
  · intro t ht hprev
    have htM : strict M t m:=strict_le_trans F HV s _ _ _ ht hi
    apply (sem _).mpr
    exact (h t htM j hj).symm.trans ((sem _).mp hprev)

theorem extractRoot (M : Model) (HV : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M)
    (hW : RectLayout M (n 0) (n 1) (s 1))
    (hc : RectCoherent M (n 0) (n 1) (s 1)) :
    ∃ Z,VLayout M (n 0) Z ∧ RectRel M (n 0) (n 1) Z (s 1) := by
  let F:=basic_facts M HV s
  let r:=n 0
  let b:=suc M (suc M r)
  obtain ⟨Z,hZ,he⟩:=comprehension_of_satisfies M HV ((rootBit (free 0) (free 1)) 0) n s b
  have he' (u : M.Num) (hu : strict M u b) :
      M.bit u Z ↔ u=suc M r ∨ M.le u r ∧ M.bit u (s 1) := by
    simpa only [rootBit,free,eq,le,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      add,one,succ,Eval,evalTerm,push,evalNatTerm_generic,suc,b,r,strict] using he u hu
  have hmark : M.bit (suc M r) Z :=
    (he' _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  have hfirst (j : M.Num) (hj : M.le j r) : M.bit j Z ↔ M.bit j (s 1) := by
    have hs : strict M j (suc M r):=(F.B11 _ _).mp hj
    rw [he' _ (strict_le_trans F HV s _ _ _ hs (le_suc F _ _ (le_refl F _)))]
    exact ⟨fun h=>(h.resolve_left hs.2).2,fun h=>Or.inr ⟨hj,h⟩⟩
  refine ⟨Z,⟨hZ,hmark,(hfirst M.zero (F.B9 _)).mpr hW.2.2⟩,?_⟩
  intro i hi j hj
  exact (coherence_from_path M HV _ _ _ hc i hi j hj).trans (hfirst j hj).symm

end ATG.PaperIVBalanced1081
