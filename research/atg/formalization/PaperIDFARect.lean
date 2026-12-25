import PaperIDFARun
import PaperIIINativePhysicalCover

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBare ATGPaperIIINativePhysicalCover
noncomputable section
set_option maxHeartbeats 3000000

def rectBit (p : Formula) : Formula :=
  .someLE (.var 1) (.someLE (.var 3)
    (.and (V0.lt (.var 1) (.var 3)) (.and (V0.lt (.var 0) (.var 4))
      (.and (.eq (.var 2) (.add (.mul (.var 1) (.var 4)) (.var 0)))
        (subBound (fun i=>if i=0 then .var 1 else if i=1 then .var 0 else .var (i+3)) id p)))))

def rectEnv {M : Model} (i r : M.Num) (n : NEnv M) : NEnv M := push i (push r n)

theorem rect_bit_sem (M : Model) (x a m : M.Num) (n : NEnv M) (s : SEnv M) (p : Formula) :
    Eval M (push x (push a (push m n))) s (rectBit p) ↔
      ∃ i r,strict M i a∧strict M r m∧x=M.add (M.mul i m) r∧Eval M (rectEnv i r n) s p := by
  simp only [rectBit,Eval,evalTerm,V0.lt,push,eval_subBound,subSEnv,Function.comp_def]
  have hn (i r : M.Num) :
      subNEnv M (push r (push i (push x (push a (push m n))))) s
        (fun k=>if k=0 then .var 1 else if k=1 then .var 0 else .var (k+3))=rectEnv i r n := by
    funext k
    cases k with
    | zero=>rfl
    | succ k=>cases k <;> rfl
  constructor
  · rintro ⟨i,hi,r,hr,hi',hr',he,hP⟩
    exact ⟨i,r,hi',hr',he,by simpa only [hn] using hP⟩
  · rintro ⟨i,r,hi,hr,he,hP⟩
    exact ⟨i,hi.1,r,hr.1,hi,hr,he,by simpa only [hn] using hP⟩

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem rect_lt_prod (a m i r : M.Num) (hi : strict M i a) (hr : strict M r m) :
    strict M (M.add (M.mul i m) r) (M.mul a m) :=
  strict_le_trans F B S _ _ _ (rect_inside_general F B S _ _ _ _ (le_refl F i) hr)
    (mul_mono F B S _ _ _ (suc_le_of_strict F _ _ hi))

theorem rect_emit (a m : M.Num) (n : NEnv M) (s : SEnv M) (p : Formula) :
    ∃ Z : M.Str,M.le (M.length Z) (M.mul a m)∧
      ∀ i r,strict M i a→strict M r m→
      (row M m i r Z↔Eval M (rectEnv i r n) s p) := by
  obtain ⟨Z,hL,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B (rectBit p)
    (push a (push m n)) s (M.mul a m)
  refine ⟨Z,hL,?_⟩
  intro i r hi hr
  unfold row
  rw [hBits _ (rect_lt_prod F B S _ _ _ _ hi hr),rect_bit_sem]
  constructor
  · rintro ⟨j,t,hj,ht,he,hP⟩
    obtain ⟨h1,h2⟩:=rect_unique_general F B S _ _ _ _ _ hr ht he
    subst j;subst t;exact hP
  · intro hP
    exact ⟨i,r,hi,hr,rfl,hP⟩

theorem rect_cover (a m x : M.Num) (hm : strict M M.zero m) (hx : strict M x (M.mul a m)) :
    ∃ i r,strict M i a∧strict M r m∧x=M.add (M.mul i m) r := by
  obtain ⟨i,_,r,_,hQR⟩:=divmod_total F B S x m hm
  have hx' : strict M x (M.mul m a) := by rwa [mul_comm F B S]
  have hi:=divmod_quotient_bound F B S _ _ _ _ _ hQR hx'
  exact ⟨i,r,hi,hQR.2,by rw [mul_comm F B S];exact hQR.1⟩

theorem positive_of_strict (a m : M.Num) (ha : strict M a m) : strict M M.zero m := by
  refine ⟨F.B9 _,?_⟩
  intro he
  exact ha.2 (F.B7 _ _ ha.1 (he ▸ F.B9 _))

#print axioms rect_bit_sem
#print axioms rect_lt_prod
#print axioms rect_emit
#print axioms rect_cover
#print axioms positive_of_strict
end
end PaperI.RelDFA
