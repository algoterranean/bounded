import PNP.Meta.PADSound
namespace ATG.PAResearch.L2669
open PNP.Meta.PA

-- Alternative truth evaluation for the existing codable fragment.
-- Universal quantification is deliberately false, while every other
-- constructor uses its ordinary semantics. This is not a PA model.
def noAllEval (ρ:Nat→Nat):DFormula→Prop
  | .eq s t=>s.evalE ρ=t.evalE ρ
  | .imp A B=>noAllEval ρ A→noAllEval ρ B
  | .neg A=>¬noAllEval ρ A
  | .all _=>False
  | .ex A=>∃n:Nat,noAllEval (pushE n ρ) A

theorem noAll_subst (t:PATerm) (ht:t.Closed) (A:DFormula) (k:Nat) (ρ:Nat→Nat):
    noAllEval ρ (substD k t A)↔noAllEval (insertE k t.eval ρ) A := by
  induction A generalizing k ρ with
  | eq s u=>
    change ((substTk k t s).evalE ρ=(substTk k t u).evalE ρ)↔_
    rw [substTk_evalE t ht s k ρ,substTk_evalE t ht u k ρ]
    rfl
  | imp A B ih jh=>
    change (noAllEval ρ (substD k t A)→noAllEval ρ (substD k t B))↔_
    rw [ih,jh];rfl
  | neg A ih=>
    change (¬noAllEval ρ (substD k t A))↔_
    rw [ih];rfl
  | all A ih=>rfl
  | ex A ih=>
    change (∃n, noAllEval (pushE n ρ) (substD (k+1) t A))↔
      (∃n,noAllEval (pushE n (insertE k t.eval ρ)) A)
    apply exists_congr
    intro n
    rw [ih,show insertE (k+1) t.eval (pushE n ρ)=pushE n (insertE k t.eval ρ) from funext (insertE_push k t.eval n ρ)]

theorem noAll_inst (t:PATerm) (ht:t.Closed) (A:DFormula) (ρ:Nat→Nat):
    noAllEval ρ (A.inst t)↔noAllEval (pushE t.eval ρ) A := by
  rw [DFormula.inst,noAll_subst t ht]
  have he:insertE 0 t.eval ρ=pushE t.eval ρ:=by
    funext i
    cases i with
    | zero=>rfl
    | succ i=>simp [insertE,pushE]
  rw [he]

-- All 22 actual constructors preserve the alternative evaluation.
-- Thus no top-level universal sentence is derivable in this kernel.
theorem actual_kernel_noAll_sound : ∀ {A:DFormula},DKProof A→∀ρ:Nat→Nat,noAllEval ρ A
  | _, .ident _, _=>fun h=>h
  | _, .k _ _, _=>fun h _=>h
  | _, .s _ _ _, _=>fun h1 h2 hφ=>h1 hφ (h2 hφ)
  | _, .dn _, _=>fun hnn=>Classical.byContradiction hnn
  | _, .dn_intro _, _=>fun h hn=>hn h
  | _, .contra _ _ p,ρ=>fun hn h=>hn (actual_kernel_noAll_sound p ρ h)
  | _, .mp _ _ p q,ρ=>actual_kernel_noAll_sound p ρ (actual_kernel_noAll_sound q ρ)
  | _, .eq_refl _,_=>rfl
  | _, .eq_symm_imp _ _,_=>fun h=>h.symm
  | _, .eq_trans_imp _ _ _,_=>fun h1 h2=>h1.trans h2
  | _, .cong_succ_imp s t,ρ=>fun h=>by
    have h':s.evalE ρ=t.evalE ρ:=h
    show s.evalE ρ+1=t.evalE ρ+1
    omega
  | _, .cong_add_left_imp s t u,ρ=>fun h=>by
    have h':s.evalE ρ=t.evalE ρ:=h
    show s.evalE ρ+u.evalE ρ=t.evalE ρ+u.evalE ρ
    omega
  | _, .cong_add_right_imp u s t,ρ=>fun h=>by
    have h':s.evalE ρ=t.evalE ρ:=h
    show u.evalE ρ+s.evalE ρ=u.evalE ρ+t.evalE ρ
    omega
  | _, .cong_mul_left_imp s t u,ρ=>fun h=>by
    show s.evalE ρ*u.evalE ρ=t.evalE ρ*u.evalE ρ
    rw [show s.evalE ρ=t.evalE ρ from h]
  | _, .cong_mul_right_imp u s t,ρ=>fun h=>by
    show u.evalE ρ*s.evalE ρ=u.evalE ρ*t.evalE ρ
    rw [show s.evalE ρ=t.evalE ρ from h]
  | _, .exi A n p,ρ=>by
    have h:=(noAll_inst (PATerm.numeral n) (numeral_closed n) A ρ).mp
      (actual_kernel_noAll_sound p ρ)
    exact ⟨(PATerm.numeral n).eval,h⟩
  | _, .p_zero_ne_succ t,ρ=>by
    show ¬((0:Nat)=t.evalE ρ+1);omega
  | _, .p_succ_inj s t,ρ=>by
    show s.evalE ρ+1=t.evalE ρ+1→s.evalE ρ=t.evalE ρ;omega
  | _, .p_add_zero t,ρ=>by
    show t.evalE ρ+0=t.evalE ρ;omega
  | _, .p_add_succ s t,ρ=>by
    show s.evalE ρ+(t.evalE ρ+1)=(s.evalE ρ+t.evalE ρ)+1;omega
  | _, .p_mul_zero t,ρ=>Nat.mul_zero (t.evalE ρ)
  | _, .p_mul_succ s t,ρ=>Nat.mul_succ (s.evalE ρ) (t.evalE ρ)

theorem actual_kernel_no_universal (A:DFormula):¬DKProvable (.all A):=by
  rintro ⟨p⟩
  exact actual_kernel_noAll_sound p (fun _=>0)

theorem actual_checker_no_universal (A:DFormula):¬Prov_code (gnumDF (.all A)):=by
  intro h
  exact actual_kernel_no_universal A ((prov_code_iff _).mp h)

-- ∀x x=x, trivial in ordinary PA, is nevertheless not represented by
-- the actual code checker as a kernel theorem.
def universalIdentity : DFormula := .all (.eq (.var 0) (.var 0))

theorem universalIdentity_true : universalIdentity.evalD := fun _=>rfl

theorem universalIdentity_not_kernel : ¬Prov_code (gnumDF universalIdentity):=
  actual_checker_no_universal (.eq (.var 0) (.var 0))

#print axioms noAll_subst
#print axioms actual_kernel_noAll_sound
#print axioms actual_kernel_no_universal
#print axioms actual_checker_no_universal
#print axioms universalIdentity_true
#print axioms universalIdentity_not_kernel
end ATG.PAResearch.L2669
