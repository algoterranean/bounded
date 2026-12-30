import PNP.Meta.PATermCoding
import Mathlib.Computability.Primrec
namespace ATG.PAResearch.L2677
open PNP.Meta.PA Primrec
theorem pair_PR : Primrec₂ PNP.Meta.PA.pair:=by
  let z:Nat×Nat→Nat:=fun p=>p.1+p.2+1
  have hz:Primrec z:=Primrec.succ.comp (nat_add.comp fst snd)
  exact (nat_add.comp (nat_mul.comp hz hz) snd).to₂

theorem intSqrt_PR:Primrec intSqrt:=by
  let step:Nat→Nat→Nat:=fun n s=>if (s+1)*(s+1)≤n+1 then s+1 else s
  have hstep:Primrec₂ step:=by
    have h1:Primrec (fun p:Nat×Nat=>p.2+1):=Primrec.succ.comp snd
    exact (Primrec.ite (nat_le.comp (nat_mul.comp h1 h1) (Primrec.succ.comp fst)) h1 snd).to₂
  apply (nat_rec₁ 0 hstep).of_eq
  intro n
  induction n with
  | zero=>rfl
  | succ n ih=>simp [step,intSqrt,← ih]

theorem unpair_PR:Primrec PNP.Meta.PA.unpair:=by
  let r:Nat→Nat:=fun v=>v-intSqrt v*intSqrt v
  have hr:Primrec r:=nat_sub.comp Primrec.id (nat_mul.comp intSqrt_PR intSqrt_PR)
  exact Primrec.ite (nat_lt.comp hr intSqrt_PR)
      (Primrec.option_some.comp (Primrec.pair (nat_sub.comp (nat_sub.comp intSqrt_PR hr) (const 1)) hr))
      (const none)
#print axioms pair_PR
#print axioms intSqrt_PR
#print axioms unpair_PR
end ATG.PAResearch.L2677
