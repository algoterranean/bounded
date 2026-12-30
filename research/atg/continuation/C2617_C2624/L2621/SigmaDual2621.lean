import SigmaPrimitive2621
import BoundedChecker2573
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.TwoSorted
open Arithmetic (feval teval push)
set_option maxHeartbeats 1800000
variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "I" => expanded_induction A C0
local notation "B" => expanded_beta A C0
local notation "Q" => expanded_half A C0
local notation "G" => actualWordGraphs E H B I Q (expanded_length_laws A C0)

def sigma_equiv {p q:DFormula} (h:Sigma p)
    (he:∀(A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env),feval A ρ q↔feval A ρ p):Sigma q where
  matrix:=h.matrix
  bounded:=h.bounded
  exact:=fun A P ρ=>(he A P ρ).trans (h.exact A P ρ)

def cmpFlipD (n s:TS) (a b:NTerm) (le:Bool):DFormula :=
  .ex (.ex (dand (dand (termD (lift2 n) (lift2 s) a (.var 1))
    (termD (lift2 n) (lift2 s) b (.var 0)))
    (.neg (if le then dle (.var 1) (.var 0) else .eq (.var 1) (.var 0)))))

theorem cmpFlip_exact (n s:TS) (a b:NTerm) (le:Bool) (ρ:A.Env):
    feval E ρ (cmpFlipD n s a b le)↔¬feval E ρ (cmpD n s a b le):=by
  unfold cmpFlipD
  rw [cmpD_model E H Q G]
  change (∃x y,feval E (Arithmetic.push y (Arithmetic.push x ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,termD_model E H Q G,Arithmetic.env_lift2]
  constructor
  · rintro ⟨x,y,⟨hx,hy⟩,hc⟩
    change x=evalTerm (wordModel E Q G) (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) a at hx
    change y=evalTerm (wordModel E Q G) (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) b at hy
    subst x;subst y
    cases le <;> simp [Arithmetic.feval,Arithmetic.dle_eval E H,Arithmetic.teval,Arithmetic.push] at hc ⊢ <;> exact hc
  · intro h
    refine ⟨evalTerm (wordModel E Q G) (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) a,
      evalTerm (wordModel E Q G) (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) b,⟨rfl,rfl⟩,?_⟩
    cases le <;> simp [Arithmetic.feval,Arithmetic.dle_eval E H,Arithmetic.teval,Arithmetic.push] at h ⊢ <;> exact h

def sigma_cmpFlip (n s:TS) (a b:NTerm) (le:Bool):Sigma (cmpFlipD n s a b le):=
  sigma_ex (sigma_ex (sigma_and (sigma_and
    (sigma_term (lift2 n) (lift2 s) a _) (sigma_term (lift2 n) (lift2 s) b _))
    (sigma_of_bounded (.neg (match le with | true=>Bounded.le _ _ | false=>Bounded.eq _ _)))))

def sigma_cmp_neg (n s:TS) (a b:NTerm) (le:Bool):Sigma (.neg (cmpD n s a b le)) :=
  sigma_equiv (sigma_cmpFlip n s a b le) (fun A P ρ=>by
    rw [←feval_expanded A (core_of_literal_PA A P) ρ (.neg _),←feval_expanded A (core_of_literal_PA A P) ρ (cmpFlipD _ _ _ _ _)]
    exact (cmpFlip_exact A P _ _ _ _ _ _).symm)

-- Explicit quotient and remainder certificate for a zero bit; no
-- negation of an unbounded computation relation in the normalized graph.
def bitNoD (z i:PATerm):DFormula :=
  .ex (.ex (dand (divAt (liftT (liftT z)) (liftT (liftT i)) (.var 1))
    (dand (drem (.var 1) twoT (.var 0)) (.neg (.eq (.var 0) (.succ .zero))))))

theorem bitNo_exact (z i:PATerm) (ρ:A.Env):
    feval E ρ (bitNoD z i)↔¬feval E ρ (bitD z i):=by
  rw [bitD_internal E H Q]
  unfold bitNoD BitRel
  change (∃y r,feval E (Arithmetic.push r (Arithmetic.push y ρ)) (dand _ _))↔_
  have hrem (y r:A.α):feval E (Arithmetic.push r (Arithmetic.push y ρ)) (drem (.var 1) twoT (.var 0))↔r=(E).rem y (twoA E):=by
    apply Arithmetic.drem_eval E H
    exact (H).succPos _
  simp only [Arithmetic.dand_eval,divAt_eval A P,Arithmetic.liftT_eval,hrem]
  constructor
  · rintro ⟨y,r,hy,he,hn⟩ ⟨w,hw,hv⟩
    have hyw:=div_internal_unique E H I Q _ _ _ _ hy hw
    subst w
    exact hn (he.trans hv)
  · intro hn
    obtain ⟨y,hy⟩:=div_internal_total E H B I Q (teval E ρ z) (teval E ρ i)
    exact ⟨y,(E).rem y (twoA E),hy,rfl,fun he=>hn ⟨y,hy,he⟩⟩

def sigma_bitNo (z i:PATerm):Sigma (bitNoD z i):=
  sigma_ex (sigma_ex (sigma_and (sigma_divAt _ _ _)
    (sigma_and (sigma_rem _ _ _) (sigma_of_bounded (.neg (.eq _ _))))))

def sigma_bit_neg (z i:PATerm):Sigma (.neg (bitD z i)) :=
  sigma_equiv (sigma_bitNo z i) (fun A P ρ=>by
    rw [←feval_expanded A (core_of_literal_PA A P) ρ (.neg _),←feval_expanded A (core_of_literal_PA A P) ρ (bitNoD _ _)]
    exact (bitNo_exact A P _ _ _).symm)

def termBit (n s:TS) (t:NTerm) (j:Nat):DFormula :=
  .ex (dand (termD (liftMap n) (liftMap s) t (.var 0)) (bitD (liftT (s j)) (.var 0)))
def termBitNo (n s:TS) (t:NTerm) (j:Nat):DFormula :=
  .ex (dand (termD (liftMap n) (liftMap s) t (.var 0)) (.neg (bitD (liftT (s j)) (.var 0))))

theorem termBitNo_exact (n s:TS) (t:NTerm) (j:Nat) (ρ:A.Env):
    feval E ρ (termBitNo n s t j)↔¬feval E ρ (termBit n s t j):=by
  unfold termBitNo termBit
  change (∃x,feval E (Arithmetic.push x ρ) (dand _ _))↔¬∃x,feval E (Arithmetic.push x ρ) (dand _ _)
  simp only [Arithmetic.dand_eval,termD_model E H Q G,Arithmetic.env_liftMap]
  constructor
  · rintro ⟨x,hx,hn⟩ ⟨y,hy,hh⟩
    have he:x=y:=hx.trans hy.symm
    subst y
    exact hn hh
  · intro hn
    let x:=evalTerm (wordModel E Q G) (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) t
    exact ⟨x,rfl,fun hx=>hn ⟨x,rfl,hx⟩⟩

def sigma_termBit (n s:TS) (t:NTerm) (j:Nat):Sigma (termBit n s t j):=
  sigma_ex (sigma_and (sigma_term _ _ _ _) (sigma_bit _ _))
def sigma_termBitNo (n s:TS) (t:NTerm) (j:Nat):Sigma (termBitNo n s t j):=
  sigma_ex (sigma_and (sigma_term _ _ _ _) (sigma_bit_neg _ _))
def sigma_termBit_neg (n s:TS) (t:NTerm) (j:Nat):Sigma (.neg (termBit n s t j)):=
  sigma_equiv (sigma_termBitNo n s t j) (fun A P ρ=>by
    rw [←feval_expanded A (core_of_literal_PA A P) ρ (.neg _),←feval_expanded A (core_of_literal_PA A P) ρ (termBitNo _ _ _ _)]
    exact (termBitNo_exact A P _ _ _ _ _).symm)

def sigma_bool (o:PATerm) {p:DFormula} (hp:Sigma p) (hn:Sigma (.neg p)):Sigma (boolD o p):=
  sigma_or (sigma_and hp (sbEq _ _)) (sigma_and hn (sbEq _ _))

def sigma_bool_bounded (o:PATerm) {p:DFormula} (hp:Bounded p):Sigma (boolD o p):=
  sigma_bool o (sigma_of_bounded hp) (sigma_of_bounded (.neg hp))

#print axioms cmpFlip_exact
#print axioms sigma_cmp_neg
#print axioms bitNo_exact
#print axioms sigma_bit_neg
#print axioms termBitNo_exact
#print axioms sigma_termBit_neg
#print axioms sigma_bool
end ATG.PAResearch.L2621
