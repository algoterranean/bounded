import PaperIVBalancedLOCCompiler1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084

def fillValue (i l:E) : P :=
  let d:=xorP (bit i 2) (bit i 3)
  let e:=xorP (bit i 3) (bit i 1)
  or (and (eq l one) d) (or (and (eq l (numeral 2)) e) (and (eq l (numeral 3)) (and d e)))

def FillValue (M:Model) (i l:M.Num) (Q A B:M.Str) : Prop :=
  (l=M.one ∧ Xor (M.bit i A) (M.bit i B)) ∨
  (l=nv M 2 ∧ Xor (M.bit i B) (M.bit i Q)) ∨
  (l=nv M 3 ∧ Xor (M.bit i A) (M.bit i B) ∧ Xor (M.bit i B) (M.bit i Q))

def fillBit (u rp w:E) : P :=
  or (eq u (succ (cmpMax rp w))) (or (and (le u rp) (bit u 0))
    (or (existsN w fun i=>and (eq u (aux rp i zero)) (bit i 1))
      (existsN w fun i=>and (lt i w) (existsN (numeral 3) fun l=>
        and (eq u (aux rp i l)) (fillValue i l)))))

def FillBit (M:Model) (rp w u:M.Num) (U Q A B:M.Str) : Prop :=
  u=suc M (cmpMaxM M rp w) ∨ (M.le u rp ∧ M.bit u U) ∨
    (∃ i,M.le i w ∧ u=auxM M rp i M.zero ∧ M.bit i Q) ∨
    ∃ i,M.le i w ∧ strict M i w ∧ ∃ l,M.le l (nv M 3) ∧
      u=auxM M rp i l ∧ FillValue M i l Q A B

theorem fill_semantics (M:Model) (n:NEnv M) (s:SEnv M) :
    Eval M n s ((fillBit (free 0) (free 1) (free 2)) 0) ↔
      FillBit M (n 1) (n 2) (n 0) (s 0) (s 1) (s 2) (s 3) := by
  simp [fillBit,FillBit,fillValue,FillValue,cmpMax,cmpMaxM,aux,auxM,xorP,Xor,dim,strict,all,existsN,
    free,bit,eq,le,lt,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,
    add,mul,zero,one,succ,numeral,Eval,evalTerm,push,evalNatTerm_generic,suc,nv]

theorem fill_exists (M:Model) (HV:Satisfies M V0.Axiom) (rp w:M.Num) (U Q A B:M.Str)
    (hU:M.bit M.zero U) :
    ∃ W,VLayout M (cmpMaxM M rp w) W ∧
      (∀ u,M.le u rp→(M.bit u W ↔ M.bit u U)) ∧
      (∀ i,M.le i w→(M.bit (auxM M rp i M.zero) W ↔ M.bit i Q)) ∧
      (∀ i,strict M i w→∀ l,M.le l (nv M 3)→l≠M.zero→
        (M.bit (auxM M rp i l) W ↔ FillValue M i l Q A B)) := by
  let s:SEnv M:=fun j=>if j=0 then U else if j=1 then Q else if j=2 then A else B
  let n:NEnv M:=fun j=>if j=0 then rp else w
  let F:=basic_facts M HV s
  let R:=cmpMaxM M rp w
  let b:=suc M (suc M R)
  obtain ⟨W,hW,h⟩:=comprehension_of_satisfies M HV ((fillBit (free 0) (free 1) (free 2)) 0) n s b
  have hsem (u:M.Num) (hu:strict M u b): M.bit u W ↔ FillBit M rp w u U Q A B :=
    (h u hu).trans (fill_semantics M (push u n) s)
  have hm:M.bit (suc M R) W := (hsem _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  have below (u:M.Num) (hu:M.le u R) : strict M u b :=
    strict_le_trans F HV s _ _ _ ((F.B11 _ _).mp hu) (le_suc F _ _ (le_refl F _))
  have oldDisj (u i l:M.Num) (hu:M.le u rp) : u≠auxM M rp i l := by
    intro he
    have hh:M.le (suc M rp) u := by rw [he]; exact F.B8 _ _
    exact (neq_suc_self F rp) (F.B7 _ _ (le_suc F _ _ (le_refl F _)) (le_trans F HV s _ _ _ hh hu))
  have inj (i i' l l':M.Num) (hl:M.le l (nv M 3)) (hl':M.le l' (nv M 3))
      (he:auxM M rp i l=auxM M rp i' l') : i=i' ∧ l=l' :=
    rect_unique_general F HV s i i' l l' (nv M 4) ((F.B11 _ _).mp hl) ((F.B11 _ _).mp hl')
      (add_cancel_left F HV s (suc M rp) _ _ he)
  have old (u:M.Num) (hu:M.le u rp) : M.bit u W ↔ M.bit u U := by
    have hur:=cmp_old_coord M HV s rp w u hu
    rw [hsem u (below u hur)]
    constructor
    · rintro (he|⟨_,hh⟩|⟨i,hi,he,hh⟩|⟨i,_,hi,l,hl,he,hv⟩)
      · exact False.elim (((F.B11 _ _).mp hur).2 he)
      · exact hh
      · exact False.elim (oldDisj u i M.zero hu he)
      · exact False.elim (oldDisj u i l hu he)
    · exact fun hh=>Or.inr (Or.inl ⟨hu,hh⟩)
  refine ⟨W,⟨hW,hm,(old M.zero (F.B9 _)).mpr hU⟩,old,?_,?_⟩
  · intro i hi
    have hb:=cmp_state_bound M HV s rp w i hi
    rw [hsem _ (below _ hb)]
    constructor
    · rintro (he|⟨ha,hh⟩|⟨i',hi',he,hh⟩|⟨i',_,hi',l,hl,he,hv⟩)
      · exact False.elim (((F.B11 _ _).mp hb).2 he)
      · exact False.elim (oldDisj _ i M.zero ha rfl)
      · obtain ⟨rfl,_⟩:=inj i i' M.zero M.zero (F.B9 _) (F.B9 _) he
        exact hh
      · have hl0: l=M.zero:=(inj i i' M.zero l (F.B9 _) hl he).2.symm
        subst l
        exact False.elim (by
          have h01:=slot_zero_ne_one M HV s
          have h20:=slot_two_ne_zero M HV s
          have h30:nv M 3≠M.zero:=nv_ne F 3 0 (by decide)
          simp [FillValue,h01,Ne.symm h20,Ne.symm h30] at hv)
    · exact fun hh=>Or.inr (Or.inr (Or.inl ⟨i,hi,rfl,hh⟩))
  · intro i hi l hl hl0
    have hb:=cmp_aux_bound M HV s rp w i l hi hl
    rw [hsem _ (below _ hb)]
    constructor
    · rintro (he|⟨ha,hh⟩|⟨i',hi',he,hh⟩|⟨i',_,hi',l',hl',he,hv⟩)
      · exact False.elim (((F.B11 _ _).mp hb).2 he)
      · exact False.elim (oldDisj _ i l ha rfl)
      · exact False.elim (hl0 (inj i i' l M.zero hl (F.B9 _) he).2)
      · obtain ⟨rfl,rfl⟩:=inj i i' l l' hl hl' he
        exact hv
    · exact fun hh=>Or.inr (Or.inr (Or.inr ⟨i,hi.1,hi,l,hl,rfl,hh⟩))

end ATG.PaperIVBalanced1085
