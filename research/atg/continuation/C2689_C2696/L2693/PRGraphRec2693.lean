import PRGraphBase2693
import Mathlib.Computability.Primrec
namespace ATG.PAResearch.L2693
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2589 ATG.PAResearch.L2621
open Arithmetic (feval teval push beta)
set_option maxHeartbeats 4000000

local notation "C" => core_of_literal_PA StandardNat StandardNat_PA
local notation "E" => expanded StandardNat C
local notation "B" => expanded_beta StandardNat C

noncomputable def betaN (a c i:Nat):Nat:=beta E a c i
theorem betaAt_exact (ρ:Nat→Nat) (a c i x:PATerm):
    feval StandardNat ρ (dbeta a c i x)↔
      teval StandardNat ρ x=betaN (teval StandardNat ρ a) (teval StandardNat ρ c) (teval StandardNat ρ i):=by
  rw [←feval_expanded StandardNat C,Arithmetic.dbeta_eval E (expanded_base StandardNat C)]
  simp only [teval_expanded,betaN]

theorem std_dall (ρ:Nat→Nat) (t:PATerm) (p:DFormula):
    feval StandardNat ρ (dallBelow t p)↔
      ∀i:Nat,i<teval StandardNat ρ t→feval StandardNat (push i ρ) p:=by
  rw [pure_dall StandardNat StandardNat_PA]
  simp only [std_ltP]
  rfl

-- Environment [c,a,z,n,y,...]. Sequence base check binds the first value.
def baseD {f:Nat→Nat} (F:StandardGraph f):DFormula:=
  .ex (dand (dbeta (.var 2) (.var 1) .zero (.var 0)) (graphAt F (.var 3) (.var 0)))
def baseD_sigma {f:Nat→Nat} (F:StandardGraph f):Sigma (baseD F):=
  sigma_ex (sigma_and (sigma_beta _ _ _ _) (graphAt_sigma F _ _))
theorem baseD_exact {f:Nat→Nat} (F:StandardGraph f) (ρ:Nat→Nat):
    feval StandardNat ρ (baseD F)↔betaN (ρ 1) (ρ 0) 0=f (ρ 2):=by
  change (∃ v:Nat,feval StandardNat (push v ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_exact,graphAt_exact]
  change (∃v,v=betaN (ρ 1) (ρ 0) 0 ∧ v=f (ρ 2))↔_
  constructor
  · rintro ⟨v,rfl,h⟩;exact h
  · intro h;exact ⟨_,rfl,h⟩

-- Environment [i,c,a,z,n,y,...]. Bind u,v,r,s, with r=pair(i,u),
-- s=pair(z,r); check actual step g(s)=v.
def stepD {g:Nat→Nat} (G:StandardGraph g):DFormula:=
  .ex (.ex (.ex (.ex
    (dand (dbeta (.var 6) (.var 5) (.var 4) (.var 3))
      (dand (dbeta (.var 6) (.var 5) (.succ (.var 4)) (.var 2))
        (dand (pairAt (.var 4) (.var 3) (.var 1))
          (dand (pairAt (.var 7) (.var 1) (.var 0)) (graphAt G (.var 0) (.var 2)))))))))
def stepD_sigma {g:Nat→Nat} (G:StandardGraph g):Sigma (stepD G):=
  sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_and (sigma_beta _ _ _ _)
    (sigma_and (sigma_beta _ _ _ _) (sigma_and (pairAt_sigma _ _ _)
      (sigma_and (pairAt_sigma _ _ _) (graphAt_sigma G _ _))))))))
theorem stepD_exact {g:Nat→Nat} (G:StandardGraph g) (ρ:Nat→Nat):
    feval StandardNat ρ (stepD G)↔
      betaN (ρ 2) (ρ 1) (ρ 0+1)=g (Nat.pair (ρ 3) (Nat.pair (ρ 0) (betaN (ρ 2) (ρ 1) (ρ 0)))):=by
  change (∃u v r s:Nat,feval StandardNat (push s (push r (push v (push u ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_exact,pairAt_exact,graphAt_exact]
  change (∃u v r s,u=betaN (ρ 2) (ρ 1) (ρ 0)∧v=betaN (ρ 2) (ρ 1) (ρ 0+1)∧
    r=Nat.pair (ρ 0) u∧s=Nat.pair (ρ 3) r∧v=g s)↔_
  constructor
  · rintro ⟨u,v,r,s,rfl,rfl,rfl,rfl,h⟩;exact h
  · intro h;exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,h⟩

def recD {f g:Nat→Nat} (F:StandardGraph f) (G:StandardGraph g):DFormula:=
  .ex (.ex (dand (baseD F) (dand (dallBelow (.var 3) (stepD G))
    (dbeta (.var 1) (.var 0) (.var 3) (.var 4)))))
def recD_sigma {f g:Nat→Nat} (F:StandardGraph f) (G:StandardGraph g):Sigma (recD F G):=
  sigma_ex (sigma_ex (sigma_and (baseD_sigma F)
    (sigma_and (sigma_dall _ (stepD_sigma G)) (sigma_beta _ _ _ _))))

theorem recD_trace {f g:Nat→Nat} (F:StandardGraph f) (G:StandardGraph g) (ρ:Nat→Nat):
    feval StandardNat ρ (recD F G)↔∃a c:Nat,
      betaN a c 0=f (ρ 0)∧
      (∀i<ρ 1,betaN a c (i+1)=g (Nat.pair (ρ 0) (Nat.pair i (betaN a c i))))∧
      ρ 2=betaN a c (ρ 1):=by
  change (∃a c:Nat,feval StandardNat (push c (push a ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,baseD_exact,std_dall,stepD_exact,betaAt_exact]
  rfl

def recRun (f g:Nat→Nat) (z:Nat):Nat→Nat
  | 0=>f z
  | i+1=>g (Nat.pair z (Nat.pair i (recRun f g z i)))

theorem betaN_single (x:Nat):∃a c,betaN a c 0=x:=(B).singleton x

theorem betaN_append (a c n x:Nat):∃a' c',
    (∀i≤n,betaN a' c' i=betaN a c i)∧betaN a' c' (n+1)=x:=by
  obtain ⟨a',c',hp,hn⟩:=(B).append a c n x
  refine ⟨a',c',?_,hn⟩
  intro i hi
  apply hp i
  change leP StandardNat i n
  exact ⟨n-i,by change i+(n-i)=n;omega⟩

theorem actual_rec_history (f g:Nat→Nat) (z n:Nat):∃a c:Nat,
    betaN a c 0=f z ∧
    (∀i<n,betaN a c (i+1)=g (Nat.pair z (Nat.pair i (betaN a c i)))):=by
  induction n with
  | zero=>
    obtain ⟨a,c,h⟩:=betaN_single (f z)
    exact ⟨a,c,h,by omega⟩
  | succ n ih=>
    obtain ⟨a,c,h0,hs⟩:=ih
    obtain ⟨a',c',hp,hn⟩:=betaN_append a c n (g (Nat.pair z (Nat.pair n (betaN a c n))))
    refine ⟨a',c',(hp 0 (by omega)).trans h0,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
    · rw [hp (i+1) (by omega),hp i (by omega)]
      exact hs i hlt
    · rw [hp i (by omega),hn]

theorem rec_history_exact (f g:Nat→Nat) (z n a c:Nat)
    (h0:betaN a c 0=f z)
    (hs:∀i<n,betaN a c (i+1)=g (Nat.pair z (Nat.pair i (betaN a c i)))) :
    ∀ i≤n,betaN a c i=recRun f g z i:=by
  intro i hi
  induction i with
  | zero=>exact h0
  | succ i ih=>rw [hs i (by omega),ih (by omega),recRun]

theorem recD_exact {f g:Nat→Nat} (F:StandardGraph f) (G:StandardGraph g) (ρ:Nat→Nat):
    feval StandardNat ρ (recD F G)↔ρ 2=recRun f g (ρ 0) (ρ 1):=by
  rw [recD_trace]
  constructor
  · rintro ⟨a,c,h0,hs,he⟩
    rw [he,rec_history_exact f g (ρ 0) (ρ 1) a c h0 hs (ρ 1) (by omega)]
  · intro h
    obtain ⟨a,c,h0,hs⟩:=actual_rec_history f g (ρ 0) (ρ 1)
    exact ⟨a,c,h0,hs,h.trans (rec_history_exact f g (ρ 0) (ρ 1) a c h0 hs (ρ 1) (by omega)).symm⟩

def recAt {f g:Nat→Nat} (F:StandardGraph f) (G:StandardGraph g) (z n y:PATerm):DFormula:=
  substF (args3 z n y) (recD F G)
def recAt_sigma {f g:Nat→Nat} (F:StandardGraph f) (G:StandardGraph g) (z n y:PATerm):
    Sigma (recAt F G z n y):=sigma_subst _ (recD_sigma F G)
theorem recAt_exact {f g:Nat→Nat} (F:StandardGraph f) (G:StandardGraph g) (z n y:PATerm) (ρ:Nat→Nat):
    feval StandardNat ρ (recAt F G z n y)↔
      teval StandardNat ρ y=recRun f g (teval StandardNat ρ z) (teval StandardNat ρ n):=by
  rw [recAt,Arithmetic.substF_eval,recD_exact]
  rfl

def precGraph {f g:Nat→Nat} (F:StandardGraph f) (G:StandardGraph g):
    StandardGraph (Nat.unpaired (fun z n=>n.rec (f z) fun i h=>g (Nat.pair z (Nat.pair i h)))) where
  form:=.ex (.ex (dand (pairAt (.var 1) (.var 0) (.var 2))
    (recAt F G (.var 1) (.var 0) (.var 3))))
  sigma:=sigma_ex (sigma_ex (sigma_and (pairAt_sigma _ _ _) (recAt_sigma F G _ _ _)))
  exact:=by
    intro ρ
    change (∃z n:Nat,feval StandardNat (push n (push z ρ)) (dand _ _))↔_
    simp only [Arithmetic.dand_eval,pairAt_exact,recAt_exact]
    change (∃z n,ρ 0=Nat.pair z n∧ρ 1=recRun f g z n)↔ρ 1=Nat.unpaired _ (ρ 0)
    have hh (z n:Nat):recRun f g z n=n.rec (f z) (fun i h=>g (Nat.pair z (Nat.pair i h))) :=by
      induction n with
      | zero=>rfl
      | succ n ih=>simp [recRun,ih]
    constructor
    · rintro ⟨z,n,he,h⟩
      rw [he,Nat.unpaired,Nat.unpair_pair]; exact h.trans (hh z n)
    · intro h
      exact ⟨(ρ 0).unpair.1,(ρ 0).unpair.2,(Nat.pair_unpair _).symm,
        h.trans (hh _ _).symm⟩

theorem actual_PR_graph (f:Nat→Nat) (h:Nat.Primrec f):Nonempty (StandardGraph f):=by
  induction h with
  | zero=>exact ⟨zeroGraph⟩
  | succ=>exact ⟨succGraph⟩
  | left=>exact ⟨leftGraph⟩
  | right=>exact ⟨rightGraph⟩
  | pair hf hg ihf ihg=>obtain ⟨F⟩:=ihf;obtain ⟨G⟩:=ihg;exact ⟨pairGraph F G⟩
  | comp hf hg ihf ihg=>obtain ⟨F⟩:=ihf;obtain ⟨G⟩:=ihg;exact ⟨compGraph F G⟩
  | prec hf hg ihf ihg=>obtain ⟨F⟩:=ihf;obtain ⟨G⟩:=ihg;exact ⟨precGraph F G⟩

#print axioms recD_sigma
#print axioms recD_trace
#print axioms actual_rec_history
#print axioms recD_exact
#print axioms precGraph
#print axioms actual_PR_graph
end ATG.PAResearch.L2693
