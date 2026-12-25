import TV0ActualPair

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIIModSyntax PaperI.NativeFormula
noncomputable section

/-- Exact semantic view of the literal published MCVP matrix in an arbitrary
    arithmetic model: no standard finite layered iteration is assumed. -/
def MCVPView (M : Model) (g d : M.Num) (E G I Y : M.Str) : Prop :=
  ∀ x, strict M x g → ∀ z, strict M z d →
    (M.bit (pairM M M.zero x) Y ↔ M.bit x I) ∧
    (M.bit (pairM M (suc M z) x) Y ↔
      (M.bit (pairM M (suc M z) x) G ∧
        ∀ u,strict M u g → M.bit (pairM M (pairM M z u) x) E → M.bit (pairM M z u) Y) ∨
      (¬M.bit (pairM M (suc M z) x) G ∧
        ∃ u,strict M u g ∧ M.bit (pairM M (pairM M z u) x) E ∧ M.bit (pairM M z u) Y))

theorem mcvpView_exact (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s mcvpMatrix ↔ MCVPView M (n 0) (n 1) (s 1) (s 2) (s 3) (s 0) := by
  unfold mcvpMatrix MCVPView
  simp only [V0.lt,V0.iffB,Eval,pairT_model,evalTerm,push,strict,suc]
  constructor
  · intro h x hx z hz
    obtain ⟨hinit,hn⟩ := h x hx.1 hx z hz.1 hz
    refine ⟨⟨hinit.1,hinit.2⟩,?_⟩
    constructor
    · intro hY
      rcases hn.1 hY with ha|ho
      · exact Or.inl ⟨ha.1,fun u hu he=>ha.2 u hu.1 hu he⟩
      · obtain ⟨u,hu,hu',he,hbit⟩ := ho.2
        exact Or.inr ⟨ho.1,u,hu',he,hbit⟩
    · rintro (ha|ho)
      · exact hn.2 (Or.inl ⟨ha.1,fun u _ hu he=>ha.2 u hu he⟩)
      · obtain ⟨u,hu,he,hbit⟩ := ho.2
        exact hn.2 (Or.inr ⟨ho.1,u,hu.1,hu,he,hbit⟩)
  · intro h x hx hx' z hz hz'
    obtain ⟨hinit,hn⟩ := h x hx' z hz'
    refine ⟨⟨hinit.1,hinit.2⟩,?_⟩
    constructor
    · intro hY
      rcases hn.1 hY with ha|ho
      · exact Or.inl ⟨ha.1,fun u _ hu he=>ha.2 u hu he⟩
      · obtain ⟨u,hu,he,hbit⟩ := ho.2
        exact Or.inr ⟨ho.1,u,hu.1,hu,he,hbit⟩
    · rintro (ha|ho)
      · exact hn.2 (Or.inl ⟨ha.1,fun u hu he=>ha.2 u hu.1 hu he⟩)
      · obtain ⟨u,_,hu,he,hbit⟩ := ho.2
        exact hn.2 (Or.inr ⟨ho.1,u,hu,he,hbit⟩)

def pairE (a b : E) : E := fun d=>pairT (a d) (b d)

def modEdgeFormula (m : Nat) : Formula :=
  (existsN (free 1) fun z=>existsN (numeral m) fun u=>existsN (numeral m) fun x=>
    and (lt u (numeral m)) (and (lt x (numeral m))
      (and (eq (free 0) (pairE (pairE z u) x)) (nextRel m z u x)))) 0

variable {M : Model} (F : BasicFacts M) (H : Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem modEdge_formula_sem (m : Nat) (r k : M.Num) (X : M.Str) :
    Eval M (pairEnv k r) (fun _=>X) (modEdgeFormula m) ↔
    ∃ z,M.le z r ∧ ∃ u<m,∃ x<m,k=pairM M (pairM M z (nv M u)) (nv M x) ∧
      ((M.bit z X → x=(u+1)%m) ∧ (¬M.bit z X → x=u)) := by
  simp only [modEdgeFormula,existsN,PaperI.NativeFormula.and,lt,eq,nextRel,imp,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,bit,succ,zero,numeral,free,pairE,Eval,pairT_model,evalTerm,push,
    pairEnv,evalNatTerm_generic]
  constructor
  · rintro ⟨z,hzr,u,_,x,_,hu,hx,he,hrel⟩
    obtain ⟨U,hU,rfl⟩ := numeral_strict_exhaust F u m hu
    obtain ⟨V,hV,rfl⟩ := numeral_strict_exhaust F x m hx
    refine ⟨z,hzr,U,hU,V,hV,he,?_⟩
    refine ⟨?_,fun hn=>(numeral_eq F _ _).mp (hrel.2 hn)⟩
    intro hb
    rcases hrel.1 hb with ⟨hl,he⟩|⟨he,hz⟩
    · change strict M (nv M (U+1)) (nv M m) at hl
      change nv M V=nv M (U+1) at he
      have hlt := (numeral_lt F _ _).mp hl
      rw [Nat.mod_eq_of_lt hlt]
      exact (numeral_eq F _ _).mp he
    · change nv M (U+1)=nv M m at he
      have hm := (numeral_eq F _ _).mp he
      rw [hm,Nat.mod_self]
      exact (numeral_eq F _ _).mp hz
  · rintro ⟨z,hzr,u,hu,x,hx,he,hrel⟩
    have hu' := (numeral_lt F _ _).mpr hu
    have hx' := (numeral_lt F _ _).mpr hx
    refine ⟨z,hzr,nv M u,hu'.1,nv M x,hx'.1,hu',hx',he,?_⟩
    refine ⟨?_,fun hn=>(numeral_eq F _ _).mpr (hrel.2 hn)⟩
    intro hb
    by_cases h : u+1<m
    · refine Or.inl ⟨(numeral_lt F _ _).mpr h,?_⟩
      change nv M x=nv M (u+1)
      exact (numeral_eq F _ _).mpr ((hrel.1 hb).trans (Nat.mod_eq_of_lt h))
    · have hz : u+1=m := by omega
      refine Or.inr ⟨?_,?_⟩
      · change nv M (u+1)=nv M m
        exact (numeral_eq F _ _).mpr hz
      · change nv M x=nv M 0
        apply (numeral_eq F _ _).mpr
        rw [hrel.1 hb,hz,Nat.mod_self]

theorem modEdge_build (m : Nat) (r : M.Num) (X : M.Str) :
    ∃ Eword : M.Str,∀ z, M.le z r→∀ u<m,∀ x<m,
      M.bit (pairM M (pairM M z (nv M u)) (nv M x)) Eword ↔
      ((M.bit z X → x=(u+1)%m) ∧ (¬M.bit z X → x=u)) := by
  let b := suc M (pairM M (pairM M r (nv M m)) (nv M m))
  obtain ⟨Eword,_,hbits⟩ := comprehension_of_satisfies M H (modEdgeFormula m)
    (fun _=>r) (fun _=>X) b
  refine ⟨Eword,?_⟩
  intro z hz u hu x hx
  have Hlen : strict M (pairM M (pairM M z (nv M u)) (nv M x)) b := by
    apply (F.B11 _ _).mp
    exact pairM_mono F H s _ _ _ _ (pairM_mono F H s _ _ _ _ hz (nv_le F _ _ hu.le))
      (nv_le F _ _ hx.le)
  rw [hbits _ Hlen]
  have henv : push (pairM M (pairM M z (nv M u)) (nv M x)) (fun _=>r)=
      pairEnv (pairM M (pairM M z (nv M u)) (nv M x)) r := by
    funext i
    cases i <;> rfl
  rw [henv,modEdge_formula_sem F H s]
  constructor
  · rintro ⟨z',hz',u',hu',x',hx',he,hr⟩
    obtain ⟨he1,he2⟩ := pairM_injective F H s _ _ _ _ he
    obtain ⟨he3,he4⟩ := pairM_injective F H s _ _ _ _ he1
    have hU := (numeral_eq F _ _).mp he4
    have hX := (numeral_eq F _ _).mp he2
    subst z' u' x'
    exact hr
  · intro hr
    exact ⟨z,hz,u,hu,x,hx,rfl,hr⟩

#print axioms mcvpView_exact
#print axioms modEdge_formula_sem
#print axioms modEdge_build
end
end ATG.GuardedResourcePrograms
