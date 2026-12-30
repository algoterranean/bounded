import BareMajorant2877
import PairedSchema2853
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open ATG.PAResearch.L2669
open Arithmetic (feval teval push)
set_option maxHeartbeats 2000000

-- Genuine pure arithmetic terms: each bit uses one multiplication by
-- the fixed numeral 2, not two copies of the lower term.
def bitsValue2885:List Bool→Nat
  | []=>0
  | b::bs=>2*bitsValue2885 bs+(if b then 1 else 0)
def bitsTerm2885:List Bool→PATerm
  | []=>.zero
  | b::bs=>if b then .succ (.mul (.succ (.succ .zero)) (bitsTerm2885 bs))
            else .mul (.succ (.succ .zero)) (bitsTerm2885 bs)
def termSize2885:PATerm→Nat
  | .var _ | .zero=>1
  | .succ t=>1+termSize2885 t
  | .add s t | .mul s t=>1+termSize2885 s+termSize2885 t

def formulaSize2885:DFormula→Nat
  | .eq s t=>1+termSize2885 s+termSize2885 t
  | .neg f | .all f | .ex f=>1+formulaSize2885 f
  | .imp f g=>1+formulaSize2885 f+formulaSize2885 g

theorem bitsTermSize2885(bs:List Bool):termSize2885 (bitsTerm2885 bs)≤5*bs.length+1:=by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>cases b <;> simp [bitsTerm2885,termSize2885] <;> omega

theorem bitsTermValue2885(bs:List Bool)(ρ:Nat→Nat):teval StandardNat ρ (bitsTerm2885 bs)=bitsValue2885 bs:=by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    cases b <;> simp only [bitsTerm2885,bitsValue2885,Arithmetic.teval,Bool.false_eq_true,ite_false,ite_true]
    all_goals rw [ih];rfl

theorem liftSize2885(t:PATerm):termSize2885 (liftT t)=termSize2885 t:=by
  induction t <;> simp [liftT,termSize2885, *]

theorem underSize2885(s:TS)(K:Nat)(hK:1≤K)(hs:∀i,termSize2885 (s i)≤K):
    ∀i,termSize2885 (under s i)≤K:=by
  intro i
  cases i with
  | zero=>exact hK
  | succ i=>simpa [under,liftSize2885] using hs i

theorem substTermSize2885(s:TS)(K:Nat)(hK:1≤K)(hs:∀i,termSize2885 (s i)≤K)(t:PATerm):
    termSize2885 (substT s t)≤termSize2885 t*K:=by
  induction t with
  | var i=>simpa [substT,termSize2885] using hs i
  | zero=>simpa [substT,termSize2885] using hK
  | succ t ih=>simp only [substT,termSize2885,Nat.add_mul,Nat.one_mul];omega
  | add t u i j | mul t u i j=>simp only [substT,termSize2885,Nat.add_mul,Nat.one_mul];omega

theorem substFormulaSize2885(f:DFormula):
    ∀(s:TS)(K:Nat),1≤K→(∀i,termSize2885 (s i)≤K)→
      formulaSize2885 (substF s f)≤formulaSize2885 f*K:=by
  induction f with
  | eq t u=>
    intro s K h hs
    have ht:=substTermSize2885 s K h hs t
    have hu:=substTermSize2885 s K h hs u
    simp only [substF,formulaSize2885,Nat.add_mul,Nat.one_mul]
    omega
  | neg f ih=>
    intro s K h hs;have h':=ih s K h hs
    simp only [substF,formulaSize2885,Nat.add_mul,Nat.one_mul];omega
  | imp f g ih jh=>
    intro s K h hs;have h':=ih s K h hs;have h'':=jh s K h hs
    simp only [substF,formulaSize2885,Nat.add_mul,Nat.one_mul];omega
  | all f ih | ex f ih=>
    intro s K h hs
    have h':=ih (under s) K h (underSize2885 s K h hs)
    simp only [substF,formulaSize2885,Nat.add_mul,Nat.one_mul];omega

theorem compactInstanceSize2885(f:DFormula)(bs:List Bool):
    formulaSize2885 (instAny f (bitsTerm2885 bs))≤formulaSize2885 f*(5*bs.length+1):=by
  apply substFormulaSize2885 _ _ _ (by omega)
  intro i
  cases i with
  | zero=>exact bitsTermSize2885 bs
  | succ i=>change 1≤5*bs.length+1;omega

#print axioms bitsTermSize2885
#print axioms bitsTermValue2885
#print axioms liftSize2885
#print axioms substTermSize2885
#print axioms substFormulaSize2885
#print axioms compactInstanceSize2885
end ATG.PAResearch.L2781
