import PNP.Meta.PACourse
namespace ATG.PAResearch.L2517
open PNP.Meta.PA

def twoT : PATerm := .succ (.succ .zero)
def halfD (x y : PATerm) : DFormula :=
  dand (dle (.mul twoT y) x) (dlt x (.add (.mul twoT y) twoT))

theorem halfD_eval (x y : PATerm) (ρ : Nat→Nat) :
    (halfD x y).evalE ρ ↔ y.evalE ρ = x.evalE ρ / 2 := by
  unfold halfD
  rw [dand_evalE, dle_evalE, dlt_evalE]
  change (2*y.evalE ρ ≤ x.evalE ρ ∧ x.evalE ρ < 2*y.evalE ρ+2) ↔ _
  omega

def divBody : DFormula :=
  dand (dbeta (.var 1) (.var 0) .zero (.var 2))
    (dallBelow (.var 3)
      (.ex (.ex (dand (dand
        (dbeta (.var 4) (.var 3) (.var 2) (.var 1))
        (dbeta (.var 4) (.var 3) (.succ (.var 2)) (.var 0)))
        (halfD (.var 1) (.var 0))))))

theorem divBody_eval (ρ : Nat→Nat) (a b : Nat) :
    divBody.evalE (pushE b (pushE a ρ)) ↔
      betaFn a b 0=ρ 0 ∧ ∀ j<ρ 1, betaFn a b (j+1)=betaFn a b j/2 := by
  unfold divBody
  rw [dand_evalE,dbeta_evalE,dallBelow_evalE]
  constructor
  · rintro ⟨hs,hstep⟩
    refine ⟨hs.symm,?_⟩
    intro j hj
    obtain ⟨x,y,hh⟩ := hstep j hj
    rw [dand_evalE,dand_evalE,dbeta_evalE,dbeta_evalE,halfD_eval] at hh
    obtain ⟨⟨hx,hy⟩,hhalf⟩:=hh
    change x=betaFn a b j at hx
    change y=betaFn a b (j+1) at hy
    change y=x/2 at hhalf
    omega
  · rintro ⟨hs,hstep⟩
    refine ⟨hs.symm,?_⟩
    intro j hj
    refine ⟨betaFn a b j,betaFn a b (j+1),?_⟩
    rw [dand_evalE,dand_evalE,dbeta_evalE,dbeta_evalE,halfD_eval]
    exact ⟨⟨rfl,rfl⟩,hstep j hj⟩

theorem divBody_exact (ρ : Nat→Nat) (a b : Nat)
    (h : divBody.evalE (pushE b (pushE a ρ))) :
    ∀ j≤ρ 1, betaFn a b j=ρ 0/2^j := by
  obtain ⟨hs,hstep⟩:=(divBody_eval ρ a b).mp h
  intro j
  induction j with
  | zero => intro _; simpa using hs
  | succ j ih =>
    intro hj
    rw [hstep j (by omega),ih (by omega),Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem divBody_exists (ρ : Nat→Nat) :
    ∃ a b, divBody.evalE (pushE b (pushE a ρ)) ∧
      ∀ j≤ρ 1, betaFn a b j=ρ 0/2^j := by
  obtain ⟨a,b,h⟩ := beta_exists_fn (fun j=>ρ 0/2^j) (ρ 1)
  refine ⟨a,b,?_,h⟩
  apply (divBody_eval _ _ _).mpr
  refine ⟨by simpa using h 0 (by omega),?_⟩
  intro j hj
  rw [h _ (by omega),h _ (by omega),Nat.pow_succ,Nat.div_div_eq_div_mul]

def markedLengthD : DFormula :=
  .ex (.ex (dand divBody (dbeta (.var 1) (.var 0) (.var 3) (.succ .zero))))

theorem markedLengthD_exact (ρ : Nat→Nat) :
    markedLengthD.evalE ρ ↔ ρ 0/2^(ρ 1)=1 := by
  change (∃ a b, (dand divBody _).evalE (pushE b (pushE a ρ))) ↔ _
  constructor
  · rintro ⟨a,b,h⟩
    rw [dand_evalE,dbeta_evalE] at h
    have he : 1=betaFn a b (ρ 1) := h.2
    rw [divBody_exact ρ a b h.1 _ (Nat.le_refl _)] at he
    exact he.symm
  · intro h
    obtain ⟨a,b,hbody,hseq⟩:=divBody_exists ρ
    refine ⟨a,b,?_⟩
    rw [dand_evalE,dbeta_evalE]
    exact ⟨hbody,by change 1=betaFn a b (ρ 1); rw [hseq _ (Nat.le_refl _),h]⟩

def markedBitD : DFormula :=
  .ex (.ex (dand divBody (.ex (dand
    (dbeta (.var 2) (.var 1) (.var 4) (.var 0))
    (drem (.var 0) twoT (.succ .zero))))))

theorem markedBitD_exact (ρ : Nat→Nat) :
    markedBitD.evalE ρ ↔ (ρ 0).testBit (ρ 1)=true := by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  change (∃ a b, (dand divBody _).evalE (pushE b (pushE a ρ))) ↔ _
  constructor
  · rintro ⟨a,b,h⟩
    rw [dand_evalE] at h
    obtain ⟨v,hv⟩:=h.2
    rw [dand_evalE,dbeta_evalE,drem_evalE _ _ _ _ (by change 2 ≠ 0; decide)] at hv
    have he : v=betaFn a b (ρ 1) := hv.1
    have hm : 1=v%2 := hv.2
    rw [he,divBody_exact ρ a b h.1 _ (Nat.le_refl _)] at hm
    exact hm.symm
  · intro h
    obtain ⟨a,b,hbody,hseq⟩:=divBody_exists ρ
    refine ⟨a,b,?_⟩
    rw [dand_evalE]
    refine ⟨hbody,ρ 0/2^(ρ 1),?_⟩
    rw [dand_evalE,dbeta_evalE,drem_evalE _ _ _ _ (by change 2 ≠ 0; decide)]
    exact ⟨(hseq _ (Nat.le_refl _)).symm,h.symm⟩

#print axioms markedLengthD_exact
#print axioms markedBitD_exact
end ATG.PAResearch.L2517
