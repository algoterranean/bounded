import PaperIIICNBareAppend

namespace ATGPaperIIICNBareTotal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare
open ATGPaperIIICNBarePow ATGPaperIIICNBareMask ATGPaperIIICNBarePPow ATGPaperIIICNBareRecords
open ATGPaperIIICNBareInverse ATGPaperIIICNBareAppend

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

/-- Actual bounded syntax for the normalized compact record used in the
    strong induction. All four existential numbers have explicit bounds. -/
def normalExists (y : E) : P :=
  existsN y fun x=>existsN (sq y) fun t=>existsN (sq t) fun a=>existsN (sq t) fun b=>
    and (lt zero x) (and (lt one y) (and (le (numeral 4) t) (and (lt y t)
      (and (ppow2 t) (and (lt a (sq t)) (and (lt b (sq t))
        (and (ext (numeral 4) a one) (and (ext (numeral 4) b (numeral 2))
          (and (all y fun u=>imp (and (le (numeral 4) u) (ppow2 u)) (stepRel u a b))
            (and (ext t a x) (ext t b y)))))))))))

def NormalData (M : Model) (y : M.Num) : Prop :=
  ∃ x,M.le x y ∧ ∃ t,M.le t (M.mul y y) ∧ ∃ a,M.le a (M.mul t t) ∧
  ∃ b,M.le b (M.mul t t) ∧ strict M M.zero x ∧ strict M M.one y ∧
    M.le (nv M 4) t ∧ strict M y t ∧ PPow2M M t ∧ strict M a (M.mul t t) ∧
    strict M b (M.mul t t) ∧ ExtM M (nv M 4) a M.one ∧ ExtM M (nv M 4) b (nv M 2) ∧
    (∀ u,M.le u y→(M.le (nv M 4) u ∧ PPow2M M u)→StepM M u a b) ∧ ExtM M t a x ∧ ExtM M t b y

omit F HV s in
set_option maxHeartbeats 3000000 in
theorem normal_data_eval (M : Model) (y : M.Num) (s : SEnv M) :
    Eval M (fun _=>y) s (normalExists (free 0) 0) ↔ NormalData M y := by
  simp [normalExists,NormalData,ppow2,PPow2M,mask,MaskM,pow2,Pow2M,pow4,Pow4M,lenBit,LenBitM,sqrtRel,SqrtM,
    rem,RemM,divides,DvdM,qr,QRM,ext,ExtM,stepRel,StepM,sq,dbl,all,existsN,free,eq,le,lt,imp,
    iff,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
    numeral,Eval,evalTerm,push,evalNatTerm_generic,nv,suc,strict,iff_iff_implies_and_implies]

omit F HV s in
theorem normal_exists_eval (M : Model) (y : M.Num) (s : SEnv M) :
    Eval M (fun _=>y) s (normalExists (free 0) 0) ↔ ∃ x a b t,Normal M x y a b t := by
  rw [normal_data_eval]
  constructor
  · rintro ⟨x,hx,t,ht,a,ha,b,hb,hx0,hy1,h4,hyT,hpp,ha',hb',hA,hB,hstep,hendA,hendB⟩
    exact ⟨x,a,b,t,⟨hx,hx0,hy1,h4,hyT,⟨hpp,ht,hA,hB,hstep⟩,ha',hb',hendA,hendB⟩⟩
  · rintro ⟨x,a,b,t,H⟩
    exact ⟨x,H.xBound,t,H.hist.upper,a,H.aBound.1,b,H.bBound.1,H.xpos,H.ypos,H.t4,H.tAbove,
      H.hist.terminal,H.aBound,H.bBound,H.hist.startA,H.hist.startB,H.hist.step,H.endA,H.endB⟩

theorem square_or_double_reduce (y : M.Num) (Hy : Pow2M M y) (hy : strict M (nv M 2) y) :
    ∃ u,Pow2M M u ∧ strict M M.one u ∧ strict M u y ∧
      ∃ bit : Bool,y=nextY M u bit := by
  obtain ⟨u,hu,Hp,h⟩ := pow2_square_or_double_square F HV s y Hy
  have hu1 : strict M M.one u := by
    refine ⟨one_le_positive F HV s _ Hp.1,?_⟩
    intro he
    rw [← he,one_mul F HV s] at h
    rcases h with h|h
    · rw [h,← nv_one F HV s] at hy
      exact hy.2 (F.B7 _ _ hy.1 (nv_le F 1 2 (by decide)))
    · rw [mul_one F HV s] at h
      exact hy.2 h.symm
  have husq : strict M u (M.mul u u) := by
    have hh := mul_strict F HV s M.one u u hu1 Hp.1
    rwa [one_mul F HV s] at hh
  rcases h with h|h
  · exact ⟨u,Hp,hu1,h.symm ▸ husq,false,h⟩
  · have hle := mul_le_of_pos_left F HV s (nv M 2) (M.mul u u) (two_positive F)
    exact ⟨u,Hp,hu1,strict_le_trans F HV s _ _ _ husq (h.symm ▸ hle),true,by rw [h]; exact two_mul F HV s _⟩

theorem normal_total (y : M.Num) (Hy : Pow2M M y) (hy : strict M M.one y) :
    ∃ x a b t,Normal M x y a b t := by
  let p := (imp (and (pow2 (free 0)) (lt one (free 0))) (normalExists (free 0))) 0
  let ns : NEnv M := fun _=>M.zero
  have he (y : M.Num) : Eval M (push y ns) s p ↔ (Pow2M M y→strict M M.one y→∃ x a b t,Normal M x y a b t) := by
    change (Eval M (push y ns) s (pow2 (free 0) 0) ∧ strict M M.one y →
      Eval M (push y ns) s (normalExists (free 0) 0)) ↔ _
    -- Both concrete formulas read only free slot zero; their environments
    -- agree on that slot. The remaining formulas are literal field expansions.
    have hp (P : Formula) (HS : formulaScoped 1 0 P) : Eval M (push y ns) s P ↔ Eval M (fun _=>y) s P := by
      apply formula_local P HS
      · intro i hi
        have he : i=0 := by omega
        subst i; rfl
      · intro i hi; omega
    have hp1 : formulaScoped 1 0 (pow2 (free 0) 0) := by
      simp [pow2,divides,formulaScoped,termScoped,all,existsN,free,eq,lt,imp,PaperI.NativeFormula.and,
        mul,zero,one,numeral,natTerm_scoped]
    have hp2 : formulaScoped 1 0 (normalExists (free 0) 0) := by
      simp [normalExists,ppow2,mask,pow2,pow4,lenBit,sqrtRel,rem,divides,qr,ext,stepRel,
        formulaScoped,termScoped,all,existsN,free,eq,le,lt,imp,iff,PaperI.NativeFormula.and,
        PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,sq,dbl,numeral,natTerm_scoped]
    rw [hp _ hp1,hp _ hp2,pow2_eval M y s,normal_exists_eval M y s]
    exact ⟨fun h h1 h2=>h ⟨h1,h2⟩,fun h h1=>h h1.1 h1.2⟩
  have hh := strong_induction F HV s p ns y (by
    intro t IH
    apply (he t).mpr
    intro Ht ht
    have h2 := suc_le_of_strict F _ _ ht
    rw [← nv_two F HV s] at h2
    by_cases h:t=nv M 2
    · subst t; exact ⟨M.one,nv M 4,nv M 8,nv M 4,normal_base F HV s⟩
    · obtain ⟨u,Hu,hu1,hut,bit,hY⟩ := square_or_double_reduce F HV s t Ht ⟨h2,Ne.symm h⟩
      obtain ⟨x,a,b,v,Hr⟩ := (he u).mp (IH u hut) Hu hu1
      have Hnew := normal_append F HV s x u a b v Hr bit
      exact ⟨_,_,_,_,hY.symm ▸ Hnew⟩)
  exact (he y).mp hh Hy hy

theorem cn_graph_exists (y : M.Num) (Hy : Pow2M M y) :
    ∃ x,M.le x y ∧ Rel M cnExp s x y := by
  by_cases he:y=M.one
  · subst y; exact ⟨M.zero,F.B9 _,cn_zero M s⟩
  · obtain ⟨x,a,b,t,H⟩ := normal_total F HV s y Hy ⟨one_le_positive F HV s y Hy.1,Ne.symm he⟩
    exact ⟨x,H.xBound,normal_graph F HV s x y a b t H⟩

end ATGPaperIIICNBareTotal
#print axioms ATGPaperIIICNBareTotal.normal_data_eval
#print axioms ATGPaperIIICNBareTotal.normal_exists_eval
#print axioms ATGPaperIIICNBareTotal.square_or_double_reduce
#print axioms ATGPaperIIICNBareTotal.normal_total
#print axioms ATGPaperIIICNBareTotal.cn_graph_exists
