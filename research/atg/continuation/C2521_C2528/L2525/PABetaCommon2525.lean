import PAChinese2525
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (teval feval push beta)
variable (A : Arithmetic)

def Dvd (d x:A.α) : Prop := ∃ q,x=A.mul d q

def dvdD (d x:PATerm) : DFormula :=
  .ex (.eq (liftT x) (.mul (liftT d) (.var 0)))

theorem dvdD_internal (C:Core A) (ρ:A.Env) (d x:PATerm) :
    feval (expanded A C) ρ (dvdD d x)↔Dvd A (teval (expanded A C) ρ d) (teval (expanded A C) ρ x) := by
  change (∃ q,teval (expanded A C) (push q ρ) (liftT x)=
    A.mul (teval (expanded A C) (push q ρ) (liftT d)) q)↔_
  simp only [Arithmetic.liftT_eval]
  rfl

def copD (m n:PATerm) : DFormula :=
  .ex (.ex (dor
    (.eq (.mul (.var 1) (liftT (liftT m))) (.succ (.mul (.var 0) (liftT (liftT n)))))
    (.eq (.mul (.var 0) (liftT (liftT n))) (.succ (.mul (.var 1) (liftT (liftT m)))))))

theorem copD_internal (C:Core A) (ρ:A.Env) (m n:PATerm) :
    feval (expanded A C) ρ (copD m n)↔Coprime A (teval (expanded A C) ρ m) (teval (expanded A C) ρ n) := by
  change (∃ u v,feval (expanded A C) (push v (push u ρ)) (dor _ _))↔_
  constructor
  · rintro ⟨u,v,h⟩
    rw [Arithmetic.dor_eval] at h
    refine ⟨u,v,?_⟩
    simpa only [Arithmetic.feval,Arithmetic.teval,push,Arithmetic.liftT_eval] using h
  · rintro ⟨u,v,h⟩
    refine ⟨u,v,?_⟩
    rw [Arithmetic.dor_eval]
    simpa only [Arithmetic.feval,Arithmetic.teval,push,Arithmetic.liftT_eval] using h

def modAtT (b i:PATerm) : PATerm := .succ (.mul (.succ i) b)

theorem dvd_mul_right (C:Core A) (d x y:A.α) (h:Dvd A d x) :
    Dvd A d (A.mul x y) := by
  obtain ⟨q,rfl⟩:=h
  exact ⟨A.mul q y,mul_assoc A C _ _ _⟩
theorem dvd_mul_new (C:Core A) (x y:A.α) : Dvd A y (A.mul x y) :=
  ⟨x,mul_comm A C _ _⟩

def commonD : DFormula :=
  .ex (dand (dlt (.var 2) (.var 0))
    (dallBelow (.succ (.var 1))
      (.imp (dlt .zero (.var 0)) (dvdD (.var 0) (.var 1)))))

theorem commonD_internal (C:Core A) (ρ:A.Env) :
    feval (expanded A C) ρ commonD ↔ ∃ b,ltP A (ρ 1) b ∧
      ∀ d,leP A d (ρ 0)→ltP A A.zero d→Dvd A d b := by
  let H:=expanded_base A C
  change (∃ b,feval (expanded A C) (push b ρ) (dand _ _))↔_
  constructor
  · rintro ⟨b,h⟩
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval _ H,Arithmetic.dallBelow_eval _ H] at h
    refine ⟨b,h.1,?_⟩
    intro d hd hp
    have hh:=h.2 d ((lt_succ_le A C _ _).mpr hd)
    change (feval (expanded A C) (push d (push b ρ)) (dlt .zero (.var 0))→
      feval (expanded A C) (push d (push b ρ)) (dvdD (.var 0) (.var 1))) at hh
    rw [Arithmetic.dlt_eval _ H,dvdD_internal A C] at hh
    exact hh hp
  · rintro ⟨b,hb,hdiv⟩
    refine ⟨b,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval _ H,Arithmetic.dallBelow_eval _ H]
    refine ⟨hb,?_⟩
    intro d hd
    change (feval (expanded A C) (push d (push b ρ)) (dlt .zero (.var 0))→
      feval (expanded A C) (push d (push b ρ)) (dvdD (.var 0) (.var 1)))
    rw [Arithmetic.dlt_eval _ H,dvdD_internal A C]
    exact hdiv _ ((lt_succ_le A C _ _).mp hd)

theorem common_multiple (C:Core A) (n U:A.α) :
    ∃ b,ltP A U b∧∀ d,leP A d n→ltP A A.zero d→Dvd A d b := by
  let ρ:=env1 A U
  have hs:∀ i,feval (expanded A C) (push i ρ) commonD↔∃ b,ltP A U b∧
      ∀ d,leP A d i→ltP A A.zero d→Dvd A d b :=
    fun i=>commonD_internal A C _
  have hb:feval (expanded A C) (push A.zero ρ) commonD := by
    apply (hs _).mpr
    refine ⟨A.succ U,lt_self_succ A C _,?_⟩
    intro d hd hp
    exact False.elim (not_lt_zero A C _ (lt_le_trans A C _ _ _ hp hd))
  have step (i:A.α) (hi:feval (expanded A C) (push i ρ) commonD):
      feval (expanded A C) (push (A.succ i) ρ) commonD := by
    obtain ⟨b,hb,hdiv⟩:=(hs i).mp hi
    apply (hs _).mpr
    have hmul:=mul_mono_left A C (oneA A) (A.succ i) b (one_le_of_pos A C _ (succ_pos A C _))
    change leP A (A.mul b (A.succ A.zero)) (A.mul b (A.succ i)) at hmul
    rw [mul_one A C] at hmul
    refine ⟨A.mul b (A.succ i),lt_le_trans A C _ _ _ hb hmul,?_⟩
    intro d hd hp
    rcases (le_succ_cases A C _ _).mp hd with hle|he
    · exact dvd_mul_right A C _ _ _ (hdiv _ hle hp)
    · subst d
      exact dvd_mul_new A C _ _
  exact (hs n).mp (expanded_induction A C commonD ρ hb step n)

theorem modAt_gt (C:Core A) (b i:A.α) : ltP A b (modAt A b i) := by
  have hm:=mul_mono_left A C (oneA A) (A.succ i) b (one_le_of_pos A C _ (succ_pos A C _))
  change leP A (A.mul b (A.succ A.zero)) (A.mul b (A.succ i)) at hm
  rw [mul_one A C,mul_comm A C b (A.succ i)] at hm
  exact le_lt_trans A C _ _ _ hm (lt_self_succ A C _)

theorem beta_residue_bounded (C:Core A) (a b i:A.α) :
    leP A (beta (expanded A C) a b i) a :=
  rem_le A C _ _ (succ_pos A C _)

#print axioms copD_internal
#print axioms commonD_internal
#print axioms common_multiple
#print axioms modAt_gt
end ATG.PAResearch.L2525
