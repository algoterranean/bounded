import CarryWork2957
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- Actual historical packed rectangle has rank header, fixed row size,
-- and bit address rank + row*width + local. Here association is chosen
-- to coincide with the existing dynBase followed by local address.
def rowAddr2965(base width i j:A.α):A.α:=A.add (A.add base (A.mul i width)) j

include P in
theorem rowAddrBound2965(base width R i j:A.α)(hi:ltP A i R)(hj:ltP A j width):
    ltP A (rowAddr2965 A base width i j) (A.add base (A.mul R width)):=by
  have hlocal:=add_lt_mono_left A C _ _ (A.mul i width) hj
  have hupper:=mul_mono_left A C _ _ width ((succ_le_lt A C _ _).mpr hi)
  rw [mul_comm A C width (A.succ i),mul_comm A C width R,succ_mul A C] at hupper
  have h:=add_lt_mono_left A C _ _ base (lt_le_trans A C _ _ _ hlocal hupper)
  unfold rowAddr2965
  rw [add_assoc A C]
  exact h

include P in
theorem rowAddrInject2965(base width i j k l:A.α)
    (hj:ltP A j width)(hl:ltP A l width)
    (he:rowAddr2965 A base width i j=rowAddr2965 A base width k l):i=k∧j=l:=by
  unfold rowAddr2965 at he
  rw [add_assoc A C,add_assoc A C] at he
  have he':A.add (A.mul i width) j=A.add (A.mul k width) l:=
    add_cancel_left A C _ _ _ he
  let x:=A.add (A.mul i width) j
  have h1:DivRel A x width i j:=⟨by unfold x;rw [mul_comm A C],hj⟩
  have h2:DivRel A x width k l:=⟨by unfold x;rw [he',mul_comm A C],hl⟩
  exact div_unique A C _ _ _ _ _ _ h1 h2

-- f free [local,row,parameters]. h free [header bit,parameters].
-- Literal outer env [address,base,R,width,parameters].
def rowMap2965:TS
  | 0=>.var 0
  | 1=>.var 1
  | k+2=>.var (k+6)
def headerMap2965:TS
  | 0=>.var 0
  | k+1=>.var (k+4)
def rowGridD2965(f h:DFormula):DFormula:=
  dor (dand (dlt (.var 0) (.var 1)) (substF headerMap2965 h))
    (.ex (.ex (dand (dand (dlt (.var 1) (.var 4)) (dlt (.var 0) (.var 5)))
      (dand (.eq (.var 2) (.add (.add (.var 3) (.mul (.var 1) (.var 5))) (.var 0)))
        (substF rowMap2965 f)))))

def gridEnv2965(base R width:A.α)(ρ:A.Env):A.Env:=
  Arithmetic.push base (Arithmetic.push R (Arithmetic.push width ρ))

include P in
theorem rowGridExact2965(f h:DFormula)(base R width a:A.α)(ρ:A.Env):
    feval E (Arithmetic.push a (gridEnv2965 A base R width ρ)) (rowGridD2965 f h)↔
      (ltP A a base∧feval E (Arithmetic.push a ρ) h)∨
      ∃i j,ltP A i R∧ltP A j width∧a=rowAddr2965 A base width i j∧
        feval E (Arithmetic.push j (Arithmetic.push i ρ)) f:=by
  let ξ:=Arithmetic.push a (gridEnv2965 A base R width ρ)
  unfold rowGridD2965
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
  have hh:Arithmetic.envT E ξ headerMap2965=Arithmetic.push a ρ:=by
    funext k;cases k <;> rfl
  change ((ltP A a base∧feval E (Arithmetic.envT E ξ headerMap2965) h)∨
    ∃i j,feval E (Arithmetic.push j (Arithmetic.push i ξ)) (dand _ _))↔_
  rw [hh]
  apply or_congr Iff.rfl
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.dlt_eval E H,Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
  have hf:Arithmetic.envT E (Arithmetic.push j (Arithmetic.push i ξ)) rowMap2965=
      Arithmetic.push j (Arithmetic.push i ρ):=by
    funext k;rcases k with _|_|k <;> rfl
  rw [hf]
  change ((ltP A i R∧ltP A j width)∧(a=rowAddr2965 A base width i j∧
    feval E (Arithmetic.push j (Arithmetic.push i ρ)) f))↔_
  simp only [and_assoc]

-- The same represented physical W contains the whole rank header and
-- rectangle of any literal per-row bit rule, even nonstandard width,R.
include P in
theorem markedRowGrid2965(f h:DFormula)(base R width:A.α)(ρ:A.Env):
    ∃W,(M).length W=A.succ (A.add base (A.mul R width))∧
      (∀a,ltP A a base→((M).bit a W↔feval E (Arithmetic.push a ρ) h))∧
      (∀i j,ltP A i R→ltP A j width→
      ((M).bit (rowAddr2965 A base width i j) W↔
        feval E (Arithmetic.push j (Arithmetic.push i ρ)) f)):=by
  let N:=A.add base (A.mul R width)
  obtain ⟨W,hlen,hbits,_⟩:=actual_marked_comprehension A P (rowGridD2965 f h) N
    (gridEnv2965 A base R width ρ)
  refine ⟨W,hlen,?_,?_⟩
  · intro a ha
    have haN:ltP A a N:=lt_le_trans A C _ _ _ ha (add_ge_left A base (A.mul R width))
    rw [hbits a haN,rowGridExact2965 A P]
    constructor
    · rintro (⟨_,hh⟩|⟨i,j,_,_,he,_⟩)
      · exact hh
      · have hb:leP A base (rowAddr2965 A base width i j):=
          le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
        exact False.elim (lt_not_le A C _ _ ha (he.symm ▸ hb))
    · intro hh
      exact Or.inl ⟨ha,hh⟩
  · intro i j hi hj
    have ha:=rowAddrBound2965 A P base width R i j hi hj
    rw [hbits _ ha,rowGridExact2965 A P]
    constructor
    · rintro (⟨hb,_⟩|⟨k,l,_,hl,he,hh⟩)
      · have hge:leP A base (rowAddr2965 A base width i j):=
          le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
        exact False.elim (lt_not_le A C _ _ hb hge)
      · obtain ⟨hk,hl⟩:=rowAddrInject2965 A P _ _ _ _ _ _ hj hl he
        subst k;subst l;exact hh
    · intro hh
      exact Or.inr ⟨i,j,hi,hj,rfl,hh⟩

#print axioms rowAddrBound2965
#print axioms rowAddrInject2965
#print axioms rowGridExact2965
#print axioms markedRowGrid2965
end ATG.PAResearch.L2781
