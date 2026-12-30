import FiniteChoice2533
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval teval push beta)
set_option maxHeartbeats 1800000

-- A literal bounded arithmetic formula certificate, also closed under
-- capture-avoiding substitution of pure arithmetic terms. This grammar
-- has no unbounded quantifiers or arbitrary formula-truth atom.
inductive Bounded : DFormula→Type
  | eq (s t:PATerm):Bounded (.eq s t)
  | lt (s t:PATerm):Bounded (dlt s t)
  | le (s t:PATerm):Bounded (dle s t)
  | neg {p}:Bounded p→Bounded (.neg p)
  | imp {p q}:Bounded p→Bounded q→Bounded (.imp p q)
  | and {p q}:Bounded p→Bounded q→Bounded (dand p q)
  | or {p q}:Bounded p→Bounded q→Bounded (dor p q)
  | all (t:PATerm) {p}:Bounded p→Bounded (dallBelow t p)
  | ex (t:PATerm) {p}:Bounded p→Bounded (dexBelow t p)
  | subst (s:TS) {p}:Bounded p→Bounded (substF s p)

-- A real pure-arithmetic Sigma1 witness: one existential numeric witness,
-- followed by a bounded matrix; equivalence in every genuine PA model.
structure Sigma (f:DFormula) where
  matrix : DFormula
  bounded : Bounded matrix
  exact : ∀(A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env),
    feval A ρ f↔∃w:A.α,feval A (push w ρ) matrix

variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

include P in
theorem pure_dex (ρ:A.Env) (t:PATerm) (f:DFormula):
    feval A ρ (dexBelow t f)↔∃x,ltP A x (teval A ρ t)∧feval A (push x ρ) f := by
  rw [←feval_expanded A C0,Arithmetic.dexBelow_eval E H,teval_expanded A C0]
  constructor
  · rintro ⟨x,hx,he⟩;exact ⟨x,hx,(feval_expanded A C0 _ _).mp he⟩
  · rintro ⟨x,hx,he⟩;exact ⟨x,hx,(feval_expanded A C0 _ _).mpr he⟩

include P in
theorem pure_dall (ρ:A.Env) (t:PATerm) (f:DFormula):
    feval A ρ (dallBelow t f)↔∀x,ltP A x (teval A ρ t)→feval A (push x ρ) f := by
  rw [←feval_expanded A C0,Arithmetic.dallBelow_eval E H,teval_expanded A C0]
  constructor
  · intro h x hx;exact (feval_expanded A C0 _ _).mp (h x hx)
  · intro h x hx;exact (feval_expanded A C0 _ _).mpr (h x hx)

def shiftMap : TS := fun i=>.var (i+1)
def skip1 : TS
  | 0=>.var 0
  | i+1=>.var (i+2)
def skip2 : TS
  | 0=>.var 0
  | 1=>.var 1
  | i+2=>.var (i+3)

def boundedWitness (p:DFormula):DFormula :=
  dexBelow (.succ (.var 0)) (substF skip1 p)

include P in
theorem boundedWitness_eval (p:DFormula) (ρ:A.Env) (B:A.α):
    feval A (push B ρ) (boundedWitness p)↔∃w,leP A w B∧feval A (push w ρ) p := by
  unfold boundedWitness
  rw [pure_dex A P]
  have he(w:A.α):Arithmetic.envT A (push w (push B ρ)) skip1=push w ρ:=by
    funext i;cases i <;> rfl
  constructor
  · rintro ⟨w,hw,hp⟩
    rw [Arithmetic.substF_eval,he] at hp
    exact ⟨w,(lt_succ_le A (core_of_literal_PA A P) _ _).mp hw,hp⟩
  · rintro ⟨w,hw,hp⟩
    refine ⟨w,(lt_succ_le A (core_of_literal_PA A P) _ _).mpr hw,?_⟩
    rw [Arithmetic.substF_eval,he]
    exact hp

def sigma_of_bounded {p:DFormula} (h:Bounded p):Sigma p where
  matrix:=substF shiftMap p
  bounded:=.subst _ h
  exact:=by
    intro A P ρ
    have he(w:A.α):Arithmetic.envT A (push w ρ) shiftMap=ρ:=rfl
    constructor
    · intro h
      refine ⟨A.zero,?_⟩
      rw [Arithmetic.substF_eval,he];exact h
    · rintro ⟨w,h⟩
      rw [Arithmetic.substF_eval,he] at h
      exact h

def sigma_and {p q:DFormula} (a:Sigma p) (b:Sigma q):Sigma (dand p q) where
  matrix:=dand (boundedWitness a.matrix) (boundedWitness b.matrix)
  bounded:=.and (.ex _ (.subst _ a.bounded)) (.ex _ (.subst _ b.bounded))
  exact:=by
    intro A P ρ
    rw [Arithmetic.dand_eval,a.exact A P,b.exact A P]
    constructor
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      refine ⟨A.add u v,?_⟩
      rw [Arithmetic.dand_eval,boundedWitness_eval A P,boundedWitness_eval A P]
      exact ⟨⟨u,add_ge_left A _ _,hu⟩,⟨v,add_ge_right A (core_of_literal_PA A P) _ _,hv⟩⟩
    · rintro ⟨B,h⟩
      rw [Arithmetic.dand_eval,boundedWitness_eval A P,boundedWitness_eval A P] at h
      rcases h with ⟨⟨u,_,hu⟩,⟨v,_,hv⟩⟩
      exact ⟨⟨u,hu⟩,⟨v,hv⟩⟩

def sigma_or {p q:DFormula} (a:Sigma p) (b:Sigma q):Sigma (dor p q) where
  matrix:=dor (boundedWitness a.matrix) (boundedWitness b.matrix)
  bounded:=.or (.ex _ (.subst _ a.bounded)) (.ex _ (.subst _ b.bounded))
  exact:=by
    intro A P ρ
    rw [Arithmetic.dor_eval,a.exact A P,b.exact A P]
    constructor
    · rintro (⟨u,hu⟩|⟨v,hv⟩)
      · refine ⟨u,?_⟩
        rw [Arithmetic.dor_eval,boundedWitness_eval A P,boundedWitness_eval A P]
        exact Or.inl ⟨u,le_refl A (core_of_literal_PA A P) _,hu⟩
      · refine ⟨v,?_⟩
        rw [Arithmetic.dor_eval,boundedWitness_eval A P,boundedWitness_eval A P]
        exact Or.inr ⟨v,le_refl A (core_of_literal_PA A P) _,hv⟩
    · rintro ⟨B,h⟩
      rw [Arithmetic.dor_eval,boundedWitness_eval A P,boundedWitness_eval A P] at h
      rcases h with ⟨u,_,hu⟩|⟨v,_,hv⟩
      · exact Or.inl ⟨u,hu⟩
      · exact Or.inr ⟨v,hv⟩

-- Context under a bounded body variable x and the outer certificate B.
def childBound (p:DFormula):DFormula :=
  dexBelow (.succ (.var 1)) (substF skip2 p)

include P in
theorem childBound_eval (p:DFormula) (ρ:A.Env) (B x:A.α):
    feval A (push x (push B ρ)) (childBound p)↔
      ∃w,leP A w B∧feval A (push w (push x ρ)) p:=by
  unfold childBound
  rw [pure_dex A P]
  have he(w:A.α):Arithmetic.envT A (push w (push x (push B ρ))) skip2=push w (push x ρ):=by
    funext i;rcases i with _|_|i <;> rfl
  constructor
  · rintro ⟨w,hw,hp⟩
    rw [Arithmetic.substF_eval,he] at hp
    exact ⟨w,(lt_succ_le A (core_of_literal_PA A P) _ _).mp hw,hp⟩
  · rintro ⟨w,hw,hp⟩
    refine ⟨w,(lt_succ_le A (core_of_literal_PA A P) _ _).mpr hw,?_⟩
    rw [Arithmetic.substF_eval,he];exact hp

def sigma_ex {f:DFormula} (h:Sigma f):Sigma (.ex f) where
  matrix:=dexBelow (.succ (.var 0)) (childBound h.matrix)
  bounded:=.ex _ (.ex _ (.subst _ h.bounded))
  exact:=by
    intro A P ρ
    change (∃x:A.α,feval A (push x ρ) f)↔_
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨w,hw⟩:=(h.exact A P _).mp hx
      refine ⟨A.add x w,?_⟩
      rw [pure_dex A P]
      refine ⟨x,(lt_succ_le A (core_of_literal_PA A P) _ _).mpr (add_ge_left A _ _),?_⟩
      exact (childBound_eval A P _ _ _ _).mpr ⟨w,add_ge_right A (core_of_literal_PA A P) _ _,hw⟩
    · rintro ⟨B,hB⟩
      rw [pure_dex A P] at hB
      obtain ⟨x,_,hx⟩:=hB
      obtain ⟨w,_,hw⟩:=(childBound_eval A P _ _ _ _).mp hx
      exact ⟨x,(h.exact A P _).mpr ⟨w,hw⟩⟩

def sigma_dex (t:PATerm) {f:DFormula} (h:Sigma f):Sigma (dexBelow t f) where
  matrix:=dexBelow (liftT t) (childBound h.matrix)
  bounded:=.ex _ (.ex _ (.subst _ h.bounded))
  exact:=by
    intro A P ρ
    rw [pure_dex A P]
    constructor
    · rintro ⟨x,hx,hf⟩
      obtain ⟨w,hw⟩:=(h.exact A P _).mp hf
      refine ⟨w,?_⟩
      rw [pure_dex A P,Arithmetic.liftT_eval]
      exact ⟨x,hx,(childBound_eval A P _ _ _ _).mpr ⟨w,le_refl A (core_of_literal_PA A P) _,hw⟩⟩
    · rintro ⟨B,hB⟩
      rw [pure_dex A P,Arithmetic.liftT_eval] at hB
      obtain ⟨x,hx,hf⟩:=hB
      obtain ⟨w,_,hw⟩:=(childBound_eval A P _ _ _ _).mp hf
      exact ⟨x,hx,(h.exact A P _).mpr ⟨w,hw⟩⟩

-- Critical closure under a possibly nonstandard bounded universal:
-- PA collection yields a common bound on all existential certificates.
def sigma_dall (t:PATerm) {f:DFormula} (h:Sigma f):Sigma (dallBelow t f) where
  matrix:=dallBelow (liftT t) (childBound h.matrix)
  bounded:=.all _ (.ex _ (.subst _ h.bounded))
  exact:=by
    intro A P ρ
    rw [pure_dall A P]
    constructor
    · intro hall
      have ht:∀x,ltP A x (teval A ρ t)→∃w,feval A (push w (push x ρ)) h.matrix:=
        fun x hx=>(h.exact A P _).mp (hall x hx)
      obtain ⟨a,b,hc⟩:=actual_PA_collect A P h.matrix ρ (teval A ρ t) ht
      refine ⟨a,?_⟩
      rw [pure_dall A P,Arithmetic.liftT_eval]
      intro x hx
      exact (childBound_eval A P _ _ _ _).mpr ⟨beta (expanded A (core_of_literal_PA A P)) a b x,beta_residue_bounded A (core_of_literal_PA A P) _ _ _,hc x hx⟩
    · rintro ⟨B,hB⟩
      rw [pure_dall A P,Arithmetic.liftT_eval] at hB
      intro x hx
      obtain ⟨w,_,hw⟩:=(childBound_eval A P _ _ _ _).mp (hB x hx)
      exact (h.exact A P _).mpr ⟨w,hw⟩

def sigmaSubstMap (s:TS):TS
  | 0=>.var 0
  | i+1=>liftT (s i)

def sigma_subst (s:TS) {f:DFormula} (h:Sigma f):Sigma (substF s f) where
  matrix:=substF (sigmaSubstMap s) h.matrix
  bounded:=.subst _ h.bounded
  exact:=by
    intro A P ρ
    rw [Arithmetic.substF_eval,h.exact A P]
    have he(w:A.α):Arithmetic.envT A (push w ρ) (sigmaSubstMap s)=
        push w (Arithmetic.envT A ρ s):=by
      funext i;cases i
      · rfl
      · exact Arithmetic.liftT_eval A w ρ (s _)
    constructor
    · rintro ⟨w,hw⟩;refine ⟨w,?_⟩;rw [Arithmetic.substF_eval,he];exact hw
    · rintro ⟨w,hw⟩;rw [Arithmetic.substF_eval,he] at hw;exact ⟨w,hw⟩

#print axioms pure_dex
#print axioms pure_dall
#print axioms sigma_of_bounded
#print axioms sigma_and
#print axioms sigma_or
#print axioms sigma_ex
#print axioms sigma_dex
#print axioms sigma_dall
#print axioms sigma_subst
end ATG.PAResearch.L2621
