import Cost3458
namespace ATG.PAResearch.L3458
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open Arithmetic (feval beta)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P

-- [d,out,j,seqA,seqB,base,scale] after binding represented coordinate.
def affineCollectD3458:DFormula:=.ex (dand (dbeta (.var 3) (.var 4) (.var 2) (.var 0))
  (.eq (.var 1) (.add (.var 5) (.mul (.var 6) (.var 0)))))
def affineCollectEnv3458(A:Arithmetic.{0})(a b base scale:A.α):A.Env:=
  fun i=>if i=0 then a else if i=1 then b else if i=2 then base else scale

theorem affineCollectExact3458(a b base scale j out:A.α):
    feval E (Arithmetic.push out (Arithmetic.push j (affineCollectEnv3458 A a b base scale))) affineCollectD3458↔
      out=A.add base (A.mul scale (beta E a b j)):=by
  unfold affineCollectD3458
  change (∃d,feval E (Arithmetic.push d (Arithmetic.push out (Arithmetic.push j (affineCollectEnv3458 A a b base scale)))) (dand _ _))↔_
  constructor
  · rintro ⟨d,hd⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H] at hd
    change d=beta E a b j∧out=A.add base (A.mul scale d) at hd
    rw [←hd.1];exact hd.2
  · intro h
    refine ⟨beta E a b j,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H];exact ⟨rfl,h⟩

-- Construct actual represented beta row/input affine schedule from
-- any represented source-offset list, for arbitrary internal count.
include P in
theorem affineCollection3458(a b base scale count:A.α):
    ∃r s,∀j,leP A j count→beta E r s j=A.add base (A.mul scale (beta E a b j)):=by
  let ρ:=affineCollectEnv3458 A a b base scale
  obtain ⟨r,s,hrs⟩:=collect_internal E H (expanded_beta A C) (expanded_induction A C)
    (fun k hk=>(zero_or_succ A C k).resolve_left hk) affineCollectD3458 ρ (A.succ count)
    (fun j _=>⟨A.add base (A.mul scale (beta E a b j)),(affineCollectExact3458 A P a b base scale j _).mpr rfl⟩)
  exact ⟨r,s,fun j hj=>(affineCollectExact3458 A P a b base scale j _).mp (hrs j ((lt_succ_le A C _ _).mpr hj))⟩

-- Literal sign bit roster from represented numeric polarity list,
-- not a guessed Boolean state.
def signEventD3458:DFormula:=dbeta (.var 1) (.var 2) (.var 0) (nTerm3101 1)
def signEventEnv3458(A:Arithmetic.{0})(a b:A.α):A.Env:=fun i=>if i=0 then a else b
theorem signEventExact3458(a b j:A.α):
    feval E (Arithmetic.push j (signEventEnv3458 A a b)) signEventD3458↔beta E a b j=(M).one:=by
  unfold signEventD3458
  rw [Arithmetic.dbeta_eval E H,nTermEval3101 A P]
  change (num M 1=beta E a b j)↔_
  rw [show num M 1=(M).one from zero_add A C _]
  exact eq_comm
include P in
theorem signCollection3458(a b count:A.α):
    ∃s,∀j,ltP A j count→((M).bit j s↔beta E a b j=(M).one):=by
  obtain ⟨s,_,hs,_⟩:=actual_marked_comprehension A P signEventD3458 count (signEventEnv3458 A a b)
  exact ⟨s,fun j hj=>(hs j hj).trans (signEventExact3458 A P a b j)⟩
#print axioms affineCollectExact3458
#print axioms affineCollection3458
#print axioms signEventExact3458
#print axioms signCollection3458
end ATG.PAResearch.L3458
