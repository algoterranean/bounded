import PaperIIIMCVPDNFIteration

namespace ATGPaperIIIMCVPNand
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open PaperI.NativeFormula ATG.GuardedResourcePrograms ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFWires ATGPaperIIIMCVPDNFIteration
set_option linter.unusedSimpArgs false

def rail (j : E) (k : Nat) := pairE j (numeral k)
def railM (M : Model) (j : M.Num) (k : Nat) := pairM M j (nv M k)
def NANDAddr (z j a : E) := pairE (pairE z j) a
def nandWidth (M : Model) (w : M.Num) := suc M (railM M w 3)

def nandAnd : Formula :=
  let z:=free 0
  let u:=free 1
  let c:=free 2
  let w:=free 5
  (existsN w fun j=>existsN w fun a=>and (lt j w) (and (lt a w)
    (or (and (eq c (rail j 0)) (and (bit (NANDAddr z j a) 0) (eq u (rail a 1))))
      (or (and (eq c (rail j 1)) (and (bit (NANDAddr z j a) 1) (eq u (rail a 1))))
          (and (eq c (rail j 2)) (and (or (bit (NANDAddr z j a) 0) (bit (NANDAddr z j a) 1))
            (eq u (rail a 0)))))))) 0

def nandOr : Formula :=
  let u:=free 1
  let x:=free 2
  let w:=free 5
  (existsN w fun j=>and (lt j w)
    (or (and (eq x (rail j 0)) (or (eq u (rail j 0)) (eq u (rail j 1))))
        (and (eq x (rail j 1)) (eq u (rail j 2))))) 0

def nandInit : Formula :=
  let u:=free 0
  let w:=free 3
  (existsN w fun j=>and (lt j w)
    (or (and (eq u (rail j 0)) (bit j 2))
        (and (eq u (rail j 1)) (PaperI.NativeFormula.not (bit j 2))))) 0

def Wire (M : Model) (S : M.Str) (z j a : M.Num) :=
  M.bit (pairM M (pairM M z j) a) S

theorem nandAnd_sem (M : Model) (n : NEnv M) (s : SEnv M) (z u c : M.Num) :
    Edge M nandAnd n s z u c ↔
      ∃ j,strict M j (n 2) ∧ ∃ a,strict M a (n 2) ∧
      ((c=railM M j 0 ∧ Wire M (s 0) z j a ∧ u=railM M a 1) ∨
       (c=railM M j 1 ∧ Wire M (s 1) z j a ∧ u=railM M a 1) ∨
       (c=railM M j 2 ∧ (Wire M (s 0) z j a ∨ Wire M (s 1) z j a) ∧ u=railM M a 0)) := by
  simp only [Edge,nandAnd,existsN,PaperI.NativeFormula.and,PaperI.NativeFormula.or,eq,bit,lt,
    free,rail,railM,NANDAddr,pairE,Wire,numeral,Eval,evalTerm,push,pairT_model,evalNatTerm_generic]
  exact ⟨fun ⟨j,_,a,_,hj,ha,h⟩=>⟨j,hj,a,ha,h⟩,fun ⟨j,hj,a,ha,h⟩=>⟨j,hj.1,a,ha.1,hj,ha,h⟩⟩

theorem nandOr_sem (M : Model) (n : NEnv M) (s : SEnv M) (z u x : M.Num) :
    Edge M nandOr n s z u x ↔
      ∃ j,strict M j (n 2) ∧
      ((x=railM M j 0 ∧ (u=railM M j 0 ∨ u=railM M j 1)) ∨
       (x=railM M j 1 ∧ u=railM M j 2)) := by
  simp only [Edge,nandOr,existsN,PaperI.NativeFormula.and,PaperI.NativeFormula.or,eq,lt,
    free,rail,railM,pairE,numeral,Eval,evalTerm,push,pairT_model,evalNatTerm_generic]
  exact ⟨fun ⟨j,_,hj,h⟩=>⟨j,hj,h⟩,fun ⟨j,hj,h⟩=>⟨j,hj.1,hj,h⟩⟩

theorem nandInit_sem (M : Model) (n : NEnv M) (s : SEnv M) (u : M.Num) :
    Eval M (push u n) s nandInit ↔
      ∃ j,strict M j (n 2) ∧
      ((u=railM M j 0 ∧ M.bit j (s 2)) ∨
       (u=railM M j 1 ∧ ¬M.bit j (s 2))) := by
  simp only [nandInit,existsN,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,eq,lt,bit,
    free,rail,railM,pairE,numeral,Eval,evalTerm,push,pairT_model,evalNatTerm_generic]
  exact ⟨fun ⟨j,_,hj,h⟩=>⟨j,hj,h⟩,fun ⟨j,hj,h⟩=>⟨j,hj.1,hj,h⟩⟩

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem rail_bound (w x : M.Num) (hx : strict M x w) (k : Nat) (hk : k≤3) :
    strict M (railM M x k) (nandWidth M w) :=
  (F.B11 _ _).mp (pairM_mono F HV s _ _ _ _ hx.1 (nv_le F _ _ hk))

theorem rail_eq (j a : M.Num) (k l : Nat) (h : railM M j k=railM M a l) : j=a ∧ k=l := by
  obtain ⟨h1,h2⟩ := pairM_injective F HV s _ _ _ _ h
  exact ⟨h1,(numeral_eq F _ _).mp h2⟩

theorem and_at_zero (n : NEnv M) (z u j : M.Num) (hj : strict M j (n 2)) :
    Edge M nandAnd n s z u (railM M j 0) ↔
      ∃ a,strict M a (n 2) ∧ Wire M (s 0) z j a ∧ u=railM M a 1 := by
  rw [nandAnd_sem]
  constructor
  · rintro ⟨i,_,a,ha,h⟩
    rcases h with ⟨he,h⟩|⟨he,h⟩|⟨he,h⟩
    · have hji := (rail_eq F HV s _ _ _ _ he).1
      subst i; exact ⟨a,ha,h⟩
    · exact False.elim (by have := (rail_eq F HV s _ _ _ _ he).2; omega)
    · exact False.elim (by have := (rail_eq F HV s _ _ _ _ he).2; omega)
  · rintro ⟨a,ha,h⟩
    exact ⟨j,hj,a,ha,Or.inl ⟨rfl,h⟩⟩

theorem and_at_one (n : NEnv M) (z u j : M.Num) (hj : strict M j (n 2)) :
    Edge M nandAnd n s z u (railM M j 1) ↔
      ∃ a,strict M a (n 2) ∧ Wire M (s 1) z j a ∧ u=railM M a 1 := by
  rw [nandAnd_sem]
  constructor
  · rintro ⟨i,_,a,ha,h⟩
    rcases h with ⟨he,h⟩|⟨he,h⟩|⟨he,h⟩
    · exact False.elim (by have := (rail_eq F HV s _ _ _ _ he).2; omega)
    · have hji := (rail_eq F HV s _ _ _ _ he).1
      subst i; exact ⟨a,ha,h⟩
    · exact False.elim (by have := (rail_eq F HV s _ _ _ _ he).2; omega)
  · rintro ⟨a,ha,h⟩
    exact ⟨j,hj,a,ha,Or.inr (Or.inl ⟨rfl,h⟩)⟩

theorem and_at_two (n : NEnv M) (z u j : M.Num) (hj : strict M j (n 2)) :
    Edge M nandAnd n s z u (railM M j 2) ↔
      ∃ a,strict M a (n 2) ∧ (Wire M (s 0) z j a ∨ Wire M (s 1) z j a) ∧ u=railM M a 0 := by
  rw [nandAnd_sem]
  constructor
  · rintro ⟨i,_,a,ha,h⟩
    rcases h with ⟨he,h⟩|⟨he,h⟩|⟨he,h⟩
    · exact False.elim (by have := (rail_eq F HV s _ _ _ _ he).2; omega)
    · exact False.elim (by have := (rail_eq F HV s _ _ _ _ he).2; omega)
    · have hji := (rail_eq F HV s _ _ _ _ he).1
      subst i; exact ⟨a,ha,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨j,hj,a,ha,Or.inr (Or.inr ⟨rfl,h⟩)⟩

theorem or_at_zero (n : NEnv M) (z c j : M.Num) (hj : strict M j (n 2)) :
    Edge M nandOr n s z c (railM M j 0) ↔ c=railM M j 0 ∨ c=railM M j 1 := by
  rw [nandOr_sem]
  constructor
  · rintro ⟨i,_,⟨he,h⟩|⟨he,h⟩⟩
    · have hi := (rail_eq F HV s _ _ _ _ he).1
      subst i; exact h
    · exact False.elim (by have := (rail_eq F HV s _ _ _ _ he).2; omega)
  · intro h; exact ⟨j,hj,Or.inl ⟨rfl,h⟩⟩

theorem or_at_one (n : NEnv M) (z c j : M.Num) (hj : strict M j (n 2)) :
    Edge M nandOr n s z c (railM M j 1) ↔ c=railM M j 2 := by
  rw [nandOr_sem]
  constructor
  · rintro ⟨i,_,⟨he,h⟩|⟨he,h⟩⟩
    · exact False.elim (by have := (rail_eq F HV s _ _ _ _ he).2; omega)
    · have hi := (rail_eq F HV s _ _ _ _ he).1
      subst i; exact h
  · intro h; exact ⟨j,hj,Or.inr ⟨rfl,h⟩⟩

end ATGPaperIIIMCVPNand
#print axioms ATGPaperIIIMCVPNand.nandAnd_sem
#print axioms ATGPaperIIIMCVPNand.nandOr_sem
#print axioms ATGPaperIIIMCVPNand.nandInit_sem
#print axioms ATGPaperIIIMCVPNand.rail_bound
#print axioms ATGPaperIIIMCVPNand.rail_eq
#print axioms ATGPaperIIIMCVPNand.and_at_zero
#print axioms ATGPaperIIIMCVPNand.and_at_one
#print axioms ATGPaperIIIMCVPNand.and_at_two
#print axioms ATGPaperIIIMCVPNand.or_at_zero
#print axioms ATGPaperIIIMCVPNand.or_at_one
