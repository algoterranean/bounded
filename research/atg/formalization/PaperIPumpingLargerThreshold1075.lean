import PaperIPumpingLargerRun1075
namespace ATG.PaperIPumpingLarger1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073 ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def atF (C N i j d : E) : P :=
  PaperI.NativeFormula.and (lt j N) (PaperI.NativeFormula.and (atRow N i j 0)
    (existsN C fun a=>existsN C fun b=>PaperI.NativeFormula.and (spanF C j a b 1) (eq (add a d) b)))

def atRel (M : Model) (C N : M.Num) (P R : M.Str) (i j d : M.Num) : Prop :=
  strict M j N∧row M N i j R∧SpanLen M C P j d

def indexFormula : Formula :=
  (all (free 1) fun j=>all (free 2) fun d=>imp (atF (free 3) (free 1) (free 0) j d)
    (imp (lt one d) (le (free 0) j))) 0

def pathParams (M : Model) (N n C : M.Num) : NEnv M := push N (pairEnv n C)

theorem index_sem (M : Model) (i N n C : M.Num) (R P : M.Str) :
    Eval M (push i (pathParams M N n C)) (pairEnv R P) indexFormula↔
    ∀ j d,M.le j N→M.le d n→atRel M C N P R i j d→strict M M.one d→M.le i j := by
  simp only [indexFormula,pathParams,atF,atRel,SpanLen,Span,Field,spanF,fieldF,pbit,idxM,
    PaperI.NativeFormula.and,existsN,all,imp,lt,le,eq,atRow,addr,bit,free,pairE,pairT_model,numeral,evalNatTerm_generic,nv,
    add,mul,one,Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,row,strict]
  grind

def smallF (C N n p i : E) : P :=
  existsN N fun j=>existsN n fun d=>PaperI.NativeFormula.and (atF C N i j d) (le d p)
def smallFormula : Formula := smallF (free 3) (free 1) (free 2) (free 4) (free 0) 0

theorem small_sem (M : Model) (i N n C p : M.Num) (R P : M.Str) :
    Eval M (push i (push N (push n (pairEnv C p)))) (pairEnv R P) smallFormula↔
    ∃ j d,M.le j N∧M.le d n∧atRel M C N P R i j d∧M.le d p := by
  simp only [smallFormula,smallF,atF,atRel,SpanLen,Span,Field,spanF,fieldF,pbit,idxM,
    PaperI.NativeFormula.and,existsN,lt,le,eq,atRow,addr,bit,free,pairE,pairT_model,numeral,evalNatTerm_generic,nv,
    add,mul,Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,row,strict]
  grind

def firstBitFormula : Formula :=
  (PaperI.NativeFormula.or
    (existsN (free 0) fun t=>PaperI.NativeFormula.and (bit t 0)
      (all t fun k=>imp (lt k t) (PaperI.NativeFormula.not (bit k 0))))
    (all (free 0) fun k=>PaperI.NativeFormula.not (bit k 0))) 0

theorem first_bit_sem (M : Model) (i : M.Num) (Z : M.Str) :
    Eval M (fun _=>i) (fun _=>Z) firstBitFormula↔
    (∃ t,M.le t i∧M.bit t Z∧∀ k,strict M k t→¬M.bit k Z)∨
    (∀ k,M.le k i→¬M.bit k Z) := by
  simp only [firstBitFormula,existsN,all,imp,lt,bit,free,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,Eval,evalTerm,push,strict]
  grind

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S

theorem first_bit {i : M.Num} {Z : M.Str} (hB:M.bit i Z) :
    ∃ t,M.le t i∧M.bit t Z∧∀ k,strict M k t→¬M.bit k Z := by
  have hI : Eval M (fun _=>i) (fun _=>Z) firstBitFormula := by
    apply bounded_induction F HV firstBitFormula (fun _=>i) (fun _=>Z) i
    · apply (first_bit_sem _ _ _).mpr
      by_cases h:M.bit M.zero Z
      · exact Or.inl ⟨M.zero,F.B9 _,h,fun k hk=>False.elim (hk.2 (F.B7 _ _ hk.1 (F.B9 _)))⟩
      · exact Or.inr (by intro k hk he;change M.le k M.zero at hk;have hk0:=F.B7 _ _ hk (F.B9 _);subst k;exact h he)
    · intro k hk hIH
      apply (first_bit_sem _ _ _).mpr
      rcases (first_bit_sem _ _ _).mp hIH with ⟨t,ht,hT,hMin⟩|hN
      · exact Or.inl ⟨t,le_suc F _ _ ht,hT,hMin⟩
      · by_cases h:M.bit (suc M k) Z
        · exact Or.inl ⟨_,le_refl F _,h,fun j hj=>hN _ ((F.B11 _ _).mpr hj)⟩
        · exact Or.inr (fun j hj=>((le_suc_split F _ _).mp hj).elim (hN _) (fun he=>fun hb=>h (he ▸ hb)))
  exact ((first_bit_sem _ _ _).mp hI).resolve_right (fun h=>h _ (le_refl F _) hB)

variable {q n N h : M.Num} {P W T B R : M.Str} (H : Check M q n N P W T B)
variable (L:LargerRun M q n N h P R)
include H L

theorem index_if_internal {i j d : M.Num} (hi:M.le i h) (hA:At M q n N P R i j d) (hd:strict M M.one d) :
    M.le i j := by
  have hI: Eval M (push i (pathParams M N n (capM M q n N))) (pairEnv R P) indexFormula := by
    apply bounded_induction F HV indexFormula (pathParams M N n (capM M q n N)) (pairEnv R P) i
    · exact (index_sem _ _ _ _ _ _ _).mpr (fun _ _ _ _ _ _=>F.B9 _)
    · intro k hk hIH
      apply (index_sem _ _ _ _ _ _ _).mpr
      intro v e hv he hV hE
      have hkH:=strict_le_trans F HV S _ _ _ hk hi
      obtain ⟨u,a,hU,ha,han⟩:=at_exists F HV S H L hkH.1
      rcases at_step F HV S H L hkH hU hV with ⟨_,h1,h2⟩|⟨huv,hea,hBound,_⟩
      · exact False.elim (hE.2 (h1 ▸ h2.symm))
      · have hA':strict M M.one a:=strict_le_trans F HV S _ _ _ hE hea.1
        have hK: M.le k u := (index_sem _ _ _ _ _ _ _).mp hIH _ _ hU.1.1 han hU hA'
        exact le_trans F HV S _ _ _ (suc_le_suc F _ _ hK) (suc_le_of_strict F _ _ huv)
  exact (index_sem _ _ _ _ _ _ _).mp hI j d hA.1.1 (at_positive F HV S H L hi hA).2 hA hd

theorem first_small {p : M.Num} (hp:M.le M.one p) (hNh:M.le N h) :
    ∃ t,M.le t N∧(∃ j d,At M q n N P R t j d∧M.le d p)∧
      ∀ i j d,strict M i t→At M q n N P R i j d→strict M p d := by
  obtain ⟨j,d,hA,hd,hdn⟩:=at_exists F HV S H L hNh
  have hdP:M.le d p:=by
    by_contra hN
    have hpd:strict M p d:=⟨(F.B10 p d).resolve_right hN,fun e=>hN (e ▸ le_refl F _)⟩
    have hOne:=le_strict_trans F HV S _ _ _ hp hpd
    exact hA.1.2 (F.B7 _ _ hA.1.1 (index_if_internal F HV S H L hNh hA hOne))
  obtain ⟨Z,_,hZ⟩:=comprehension_of_satisfies M HV smallFormula
    (push N (push n (pairEnv (capM M q n N) p))) (pairEnv R P) (suc M N)
  have hBit:M.bit N Z:=(hZ _ ((F.B11 _ _).mp (le_refl F _))).mpr
    ((small_sem _ _ _ _ _ _ _ _).mpr ⟨j,d,hA.1.1,hdn,hA,hdP⟩)
  obtain ⟨t,ht,hT,hMin⟩:=first_bit F HV S hBit
  obtain ⟨u,e,_,_,hU,he⟩:=(small_sem _ _ _ _ _ _ _ _).mp ((hZ _ ((F.B11 _ _).mp ht)).mp hT)
  refine ⟨t,ht,⟨u,e,hU,he⟩,?_⟩
  intro i v a hi hV
  have hiN:=strict_le_trans F HV S _ _ _ hi ht
  have hiH:=le_trans F HV S _ _ _ hiN.1 hNh
  by_contra hBad
  have haP:M.le a p:=by
    rcases F.B10 a p with H|H
    · exact H
    · by_cases he:a=p
      · exact he ▸ le_refl F _
      · exact False.elim (hBad ⟨H,Ne.symm he⟩)
  exact hMin _ hi ((hZ _ ((F.B11 _ _).mp hiN.1)).mpr
    ((small_sem _ _ _ _ _ _ _ _).mpr ⟨v,a,hV.1.1,(at_positive F HV S H L hiH hV).2,hV,haP⟩))

#print axioms index_sem
#print axioms small_sem
#print axioms first_bit_sem
#print axioms first_bit
#print axioms index_if_internal
#print axioms first_small
end
end ATG.PaperIPumpingLarger1075
