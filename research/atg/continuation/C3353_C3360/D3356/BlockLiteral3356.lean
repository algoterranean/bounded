import RawTokenD3101
import FiniteFormula2981

namespace ATG.PAResearch.D3356
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open Arithmetic (teval feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P

-- Literal compact coefficient numerals. Avoid million-deep successor
-- expressions for the real rectangular grammar.
def coeffT3356(n:Nat):PATerm :=
  if h:n=0 then .zero
  else .add (.mul (nTerm3101 10) (coeffT3356 (n/10))) (nTerm3101 (n%10))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

include P in
theorem coeffTExact3356(ρ:A.Env)(n:Nat):
    teval E ρ (coeffT3356 n)=num M n := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    rw [coeffT3356]
    split
    · rename_i hn;subst n;rfl
    · rename_i hn
      simp only [Arithmetic.teval,nTermEval3101 A P,ih (n/10) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide : 1<10)),
         ]
      change A.add (A.mul (num M 10) (num M (n/10))) (num M (n%10))=num M n
      rw [←numMul2981 A P,←numAdd2973 A P,Nat.div_add_mod]

abbrev Aff3356 := Nat×Nat
def affineT3356(p:Aff3356)(q:PATerm):PATerm:=
  .add (.mul (coeffT3356 p.1) q) (coeffT3356 p.2)
noncomputable def affineI3356(p:Aff3356)(q:A.α):A.α:=
  A.add (A.mul (num M p.1) q) (num M p.2)

include P in
theorem affineTExact3356(ρ:A.Env)(p:Aff3356)(q:PATerm):
    teval E ρ (affineT3356 p q)=affineI3356 A P p (teval E ρ q):=by
  simp only [affineT3356,affineI3356,Arithmetic.teval,coeffTExact3356 A P];rfl

def blockD3356(x k q:PATerm)(off len:Aff3356):DFormula:=
  dand (.eq x (.add (affineT3356 off q) k)) (dlt k (affineT3356 len q))

include P in
theorem blockDExact3356(ρ:A.Env)(x k q:PATerm)(off len:Aff3356):
    feval E ρ (blockD3356 x k q off len)↔
    teval E ρ x=A.add (affineI3356 A P off (teval E ρ q)) (teval E ρ k)∧
    ltP A (teval E ρ k) (affineI3356 A P len (teval E ρ q)):=by
  unfold blockD3356
  rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
  change (teval E ρ x=A.add (teval E ρ (affineT3356 off q)) (teval E ρ k)∧
    ltP A (teval E ρ k) (teval E ρ (affineT3356 len q)))↔_
  rw [affineTExact3356 A P,affineTExact3356 A P]

include P in
theorem block_exists_unique3356(x off size:A.α)
    (hlo:leP A off x)(hhi:ltP A x (A.add off size)):
    ∃k,x=A.add off k∧ltP A k size∧∀k',x=A.add off k'→k'=k :=by
  obtain ⟨k,hk⟩:=hlo
  refine ⟨k,hk.symm,add_lt_cancel_left A C _ _ _ (hk.symm ▸ hhi),?_⟩
  intro k' he
  exact add_cancel_left A C _ _ _ (he.symm.trans hk.symm)

-- Literal mixed-radix split, usable on arbitrary internal ordinal.
def radixD3356(x q rem:PATerm)(base:Nat):DFormula:=
  dand (.eq x (.add (.mul (coeffT3356 base) q) rem)) (dlt rem (coeffT3356 base))

include P in
theorem radixDExact3356(ρ:A.Env)(x q rem:PATerm)(base:Nat):
    feval E ρ (radixD3356 x q rem base)↔
      DivRel A (teval E ρ x) (num M base) (teval E ρ q) (teval E ρ rem):=by
  unfold radixD3356 DivRel
  rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
  change (teval E ρ x=A.add (A.mul (teval E ρ (coeffT3356 base)) (teval E ρ q)) (teval E ρ rem)∧
    ltP A (teval E ρ rem) (teval E ρ (coeffT3356 base)))↔_
  rw [coeffTExact3356 A P]

include P in
theorem radixTotal3356(x:A.α)(base:Nat)(hb:0<base):
    ∃q r,DivRel A x (num M base) q r∧∀q' r',DivRel A x (num M base) q' r'→q'=q∧r'=r :=by
  have hpos:ltP A A.zero (num M base):=by
    have h0:base=Nat.succ (base-1):=by omega
    rw [h0,numSucc2973 A P]
    exact succ_pos A C _
  obtain ⟨q,r,h⟩:=div_exists A C x (num M base) hpos
  exact ⟨q,r,h,fun q' r' h'=>div_unique A C _ _ _ _ _ _ h' h⟩

#print axioms coeffTExact3356
#print axioms affineTExact3356
#print axioms blockDExact3356
#print axioms block_exists_unique3356
#print axioms radixDExact3356
#print axioms radixTotal3356
end ATG.PAResearch.D3356
