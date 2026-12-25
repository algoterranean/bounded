import PaperIDFANumones
import PaperIDFAInjectionRun
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3000000

def CountAt (M : Model) (h t u : M.Num) (C : M.Str) : Prop :=
  strict M u (suc M h)∧row M (suc M h) t u C

def countEnv {M : Model} (h k a b x y d : M.Num) : NEnv M :=
  fun i=>if i=0 then h else if i=1 then k else if i=2 then a else if i=3 then b
    else if i=4 then x else if i=5 then y else d

def countCompareFormula : Formula :=
  let i:=free 0
  let h:=free 1
  let k:=free 2
  let a:=free 3
  let b:=free 4
  let x:=free 5
  let y:=free 6
  let d:=free 7
  (all h fun u=>all k fun v=>
    imp (NativeFormula.and (atRow (succ h) (add a i) u 0) (atRow (succ k) (add b i) v 1))
      (NativeFormula.or (NativeFormula.and (le i d) (eq (add v x) (add u y)))
        (NativeFormula.and (lt d i) (eq (add v x) (succ (add u y)))))) 0

def DiffCompare (M : Model) (i d u v x y : M.Num) : Prop :=
  (M.le i d∧M.add v x=M.add u y)∨(strict M d i∧M.add v x=suc M (M.add u y))

theorem count_compare_sem (M : Model) (i h k a b x y d : M.Num) (C D : M.Str) :
    Eval M (push i (countEnv h k a b x y d)) (pairEnv C D) countCompareFormula↔
    ∀ u v,M.le u h→M.le v k→ row M (suc M h) (M.add a i) u C→
      row M (suc M k) (M.add b i) v D→DiffCompare M i d u v x y := by
  simp only [countCompareFormula,countEnv,DiffCompare,all,imp,NativeFormula.and,NativeFormula.or,
    atRow,addr,free,add,mul,succ,one,eq,lt,le,bit,Eval,evalTerm,push,pairEnv,if_true,if_false,
    show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
    show (5:Nat)≠0 by decide,show (5:Nat)≠1 by decide,show (5:Nat)≠2 by decide,show (5:Nat)≠3 by decide,show (5:Nat)≠4 by decide,
    row,suc,strict]
  grind

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem count_exists {h t : M.Num} {X C : M.Str} (H:CountRows M h X C) (ht:M.le t h) :
    ∃ u,CountAt M h t u C := by
  obtain ⟨u,hu,hU,_⟩:=H.2.2.1 _ ht
  exact ⟨u,hu,hU⟩

theorem count_unique {h t u v : M.Num} {X C : M.Str} (H:CountRows M h X C)
    (ht:M.le t h) (hu:CountAt M h t u C) (hv:CountAt M h t v C) : u=v :=
  oneHot_equal (H.2.2.1 _ ht) hu.1 hv.1 hu.2 hv.2

theorem count_step {h t u v : M.Num} {X C : M.Str} (H:CountRows M h X C)
    (ht:strict M t h) (hu:CountAt M h t u C) (hv:CountAt M h (suc M t) v C) :
    (M.bit t X→v=suc M u)∧(¬M.bit t X→v=u) :=
  H.2.2.2.2 t u v ht hu.1 hv.1 hu.2 hv.2

theorem count_segment_compare
    {h k a b L d x y : M.Num} {X Y C D : M.Str}
    (HC:CountRows M h X C) (HD:CountRows M k Y D)
    (ha:M.le (M.add a L) h) (hb:M.le (M.add b L) k)
    (hx:CountAt M h a x C) (hy:CountAt M k b y D)
    (hDelta:∀ i,strict M i L→
      (i=d→¬M.bit (M.add a i) X∧M.bit (M.add b i) Y)∧
      (i≠d→(M.bit (M.add a i) X↔M.bit (M.add b i) Y))) :
    ∀ i,M.le i L→∀ u v,CountAt M h (M.add a i) u C→CountAt M k (M.add b i) v D→
      DiffCompare M i d u v x y := by
  intro i hi u v hu hv
  have H:=bounded_induction F B countCompareFormula (countEnv h k a b x y d) (pairEnv C D) i
    (by
      apply (count_compare_sem M M.zero h k a b x y d C D).mpr
      intro u v hu hv hU hV
      rw [F.B3] at hU hV
      have ha0:=le_trans F B S _ _ _ (F.B8 a L) ha
      have hb0:=le_trans F B S _ _ _ (F.B8 b L) hb
      have he1:=count_unique F B S HC ha0 ⟨(F.B11 _ _).mp hu,hU⟩ hx
      have he2:=count_unique F B S HD hb0 ⟨(F.B11 _ _).mp hv,hV⟩ hy
      exact Or.inl ⟨F.B9 _,by rw [he1,he2,add_comm F B S]⟩)
    (by
      intro j hj hIH
      apply (count_compare_sem M (suc M j) h k a b x y d C D).mpr
      intro u' v' hu' hv' hU' hV'
      have hjL:=strict_le_trans F B S _ _ _ hj hi
      have haJ:=strict_le_trans F B S _ _ _ (add_strict_left F B S _ _ a hjL) ha
      have hbJ:=strict_le_trans F B S _ _ _ (add_strict_left F B S _ _ b hjL) hb
      obtain ⟨u,hu⟩:=count_exists F B S HC haJ.1
      obtain ⟨v,hv⟩:=count_exists F B S HD hbJ.1
      have hP:DiffCompare M j d u v x y :=
        (count_compare_sem M j h k a b x y d C D).mp hIH u v ((F.B11 _ _).mpr hu.1)
          ((F.B11 _ _).mpr hv.1) hu.2 hv.2
      rw [F.B4] at hU' hV'
      have hUC:=count_step F B S HC haJ hu ⟨(F.B11 _ _).mp hu',hU'⟩
      have hVD:=count_step F B S HD hbJ hv ⟨(F.B11 _ _).mp hv',hV'⟩
      have hD:=hDelta j hjL
      by_cases hEq:j=d
      · subst d
        have hBits:=hD.1 rfl
        have h0:u'=u:=hUC.2 hBits.1
        have h1:v'=suc M v:=hVD.1 hBits.2
        rcases hP with ⟨_,hP⟩|⟨hN,_⟩
        · exact Or.inr ⟨(F.B11 _ _).mp (le_refl F _),by rw [h0,h1,suc_add F B S,hP]⟩
        · exact False.elim (hN.2 rfl)
      · have hBits:=hD.2 hEq
        have hI : (M.le (suc M j) d ∧ M.add v x=M.add u y)∨
            (strict M d (suc M j)∧M.add v x=suc M (M.add u y)) := by
          rcases hP with ⟨hLe,hP⟩|⟨hLt,hP⟩
          · exact Or.inl ⟨suc_le_of_strict F _ _ ⟨hLe,hEq⟩,hP⟩
          · exact Or.inr ⟨strict_le_trans F B S _ _ _ hLt (F.B8 _ _),hP⟩
        by_cases hBit:M.bit (M.add a j) X
        · rw [hUC.1 hBit,hVD.1 (hBits.mp hBit)]
          rcases hI with ⟨hLe,hP⟩|⟨hLt,hP⟩
          · exact Or.inl ⟨hLe,by rw [suc_add F B S,suc_add F B S,hP]⟩
          · exact Or.inr ⟨hLt,by rw [suc_add F B S,suc_add F B S,hP]⟩
        · rw [hUC.2 hBit,hVD.2 (fun h=>hBit (hBits.mpr h))]
          exact hI)
  exact (count_compare_sem M i h k a b x y d C D).mp H u v
    ((F.B11 _ _).mpr hu.1) ((F.B11 _ _).mpr hv.1) hu.2 hv.2

#print axioms count_compare_sem
#print axioms count_exists
#print axioms count_unique
#print axioms count_step
#print axioms count_segment_compare
end
end PaperI.RelDFA
