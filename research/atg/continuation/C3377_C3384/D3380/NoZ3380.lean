import AllPhases3372
import Dispatcher3364
namespace ATG.PAResearch.D3380
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372
open Arithmetic (teval feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

def noZTerm3380 : PATerm→Prop
  | .var i => i≠12
  | .zero => True
  | .succ t => noZTerm3380 t
  | .add t u => noZTerm3380 t∧noZTerm3380 u
  | .mul t u => noZTerm3380 t∧noZTerm3380 u
def sameNoZ3380(ρ σ:A.Env):Prop:=∀i:Nat,i≠12→ρ i=σ i

include P in
theorem tevalNoZ3380(ρ σ:A.Env)(h:sameNoZ3380 A ρ σ)(t:PATerm)(ht:noZTerm3380 t):
    teval E ρ t=teval E σ t:=by
  induction t with
  | var i=>exact h i ht
  | zero=>rfl
  | succ t ih=>exact congrArg (E).succ (ih ht)
  | add t u ih jh=>exact congrArg₂ (E).add (ih ht.1) (jh ht.2)
  | mul t u ih jh=>exact congrArg₂ (E).mul (ih ht.1) (jh ht.2)

@[simp] theorem noZNumeral3380(n:Nat):noZTerm3380 (nTerm3101 n):=by
  induction n with
  | zero=>trivial
  | succ n ih=>exact ih
@[simp] theorem noZCoeff3380(n:Nat):noZTerm3380 (coeffT3356 n):=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    rw [coeffT3356]
    split
    · trivial
    · rename_i hn
      exact ⟨⟨noZNumeral3380 _,ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))⟩,noZNumeral3380 _⟩
@[simp] theorem noZAffine3380(p:Aff3356)(t:PATerm)(h:noZTerm3380 t):
    noZTerm3380 (affineT3356 p t):=by exact ⟨⟨noZCoeff3380 _,h⟩,noZCoeff3380 _⟩
@[simp] theorem noZIndex3380(side phase:Nat)(q loc:PATerm)(hq:noZTerm3380 q)(h:noZTerm3380 loc):
    noZTerm3380 (indexT3364 side phase q loc):=by exact ⟨noZAffine3380 _ _ hq,h⟩
@[simp] theorem noZScale3380(k c:Nat)(p:PATerm)(h:noZTerm3380 p):
    noZTerm3380 (scale3364 k c p):=by exact ⟨⟨noZCoeff3380 _,h⟩,noZCoeff3380 _⟩
@[simp] theorem noZSt3380(s i r k:Nat):noZTerm3380 (st s i r k):=by
  apply noZIndex3380
  · simp [noZTerm3380,qT]
  · apply noZScale3380;simp [noZTerm3380,pT]
@[simp] theorem noZSign3380(s:Nat):noZTerm3380 (termSign s):=by apply noZAffine3380;simp [noZTerm3380,qT]
@[simp] theorem noZClear3380(i s g:Nat):noZTerm3380 (clearT i s g):=by apply noZAffine3380;simp [noZTerm3380,qT]
@[simp] theorem noZQrew3380(g:Nat):noZTerm3380 (qrewT g):=by apply noZAffine3380;simp [noZTerm3380,qT]

include P in
theorem outNoZ3380(ρ σ:A.Env)(h:sameNoZ3380 A ρ σ)(d:PATerm)(w v m0 m1:Nat)(hd:noZTerm3380 d):
    feval E ρ (outD3364 d w v m0 m1)↔feval E σ (outD3364 d w v m0 m1):=by
  rw [outExact3364 A P,outExact3364 A P,tevalNoZ3380 A P ρ σ h d hd]
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide)]

include P in
theorem branchNoZ3380(ρ σ:A.Env)(h:sameNoZ3380 A ρ σ)(j:Nat)(f:Nat→DFormula)
    (hf:∀a,a<3→(feval E ρ (f a)↔feval E σ (f a))):
    feval E ρ (branchAction j f)↔feval E σ (branchAction j f):=by
  rw [branchActionExact3364 A P,branchActionExact3364 A P]
  rw [h 10 (by decide),h 8 (by decide),h 9 (by decide),h 7 (by decide)]
  constructor <;> rintro ⟨a,ha,hp,hh⟩
  · exact ⟨a,ha,hp,(hf a ha).mp hh⟩
  · exact ⟨a,ha,hp,(hf a ha).mpr hh⟩

include P in
theorem destNoZ3380(ρ σ:A.Env)(hh:sameNoZ3380 A ρ σ)(z q:PATerm)(f g h:DFormula)
    (hz:noZTerm3380 z)(hq:noZTerm3380 q)
    (hf:feval E ρ f↔feval E σ f)(hg:feval E ρ g↔feval E σ g)(h0:feval E ρ h↔feval E σ h):
    feval E ρ (destTree3372 z q f g h)↔feval E σ (destTree3372 z q f g h):=by
  unfold destTree3372
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.feval,Arithmetic.teval]
  rw [tevalNoZ3380 A P ρ σ hh z hz,tevalNoZ3380 A P ρ σ hh q hq,hf,hg,h0]

-- This is the exact missing z-noninterference for all literal old
-- bodies outside active finish26; invalid-side finish rejects before
-- any source destination is consumed.
include P in
theorem oldNoZ3380(ρ σ:A.Env)(h:sameNoZ3380 A ρ σ)(side phase slot w v:Nat)
    (hp:phase<27)(hn:phase≠26∨goodSide side v=false):
    feval E ρ (oldDispatch3364 side phase slot w v)↔
      feval E σ (oldDispatch3364 side phase slot w v):=by
  have hphase:phase=0∨phase=1∨phase=2∨phase=3∨phase=4∨phase=5∨phase=6∨phase=7∨phase=8∨phase=9∨
      phase=10∨phase=11∨phase=12∨phase=13∨phase=14∨phase=15∨phase=16∨phase=17∨phase=18∨phase=19∨
      phase=20∨phase=21∨phase=22∨phase=23∨phase=24∨phase=25∨phase=26:=by omega
  rcases hphase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [oldDispatch3364,Id.run,pure]
  all_goals split_ifs
  all_goals try (apply outNoZ3380 A P ρ σ h <;> simp [noZTerm3380,pT,qT])
  all_goals try (apply branchNoZ3380 A P ρ σ h;intro a ha;try split_ifs;all_goals apply outNoZ3380 A P ρ σ h <;> simp [noZTerm3380,pT,qT])
  all_goals try (apply outNoZ3380 A P ρ σ h <;> simp [noZTerm3380,pT,qT])
  all_goals simp_all

include P in
theorem arrivalNoZ3380(ρ σ:A.Env)(hh:sameNoZ3380 A ρ σ)(mv w v:Nat):
    feval E ρ (arrivalD3364 mv w v)↔feval E σ (arrivalD3364 mv w v):=by
  unfold arrivalD3364
  apply destNoZ3380 A P ρ σ hh
  · simp [noZTerm3380,pT]
  · simp [noZTerm3380,qT]
  · apply outNoZ3380 A P ρ σ hh <;> simp [noZTerm3380,pT,qT]
  · split <;> apply outNoZ3380 A P ρ σ hh <;> simp
  · split <;> apply outNoZ3380 A P ρ σ hh <;> simp

include P in
theorem cleanupNoZ3380(ρ σ:A.Env)(hh:sameNoZ3380 A ρ σ)(phase side sign w v:Nat):
    feval E ρ (cleanupD3364 phase side sign w v)↔feval E σ (cleanupD3364 phase side sign w v):=by
  unfold cleanupD3364
  split_ifs <;> apply outNoZ3380 A P ρ σ hh <;> simp

#print axioms tevalNoZ3380
#print axioms outNoZ3380
#print axioms branchNoZ3380
#print axioms destNoZ3380
#print axioms oldNoZ3380
#print axioms arrivalNoZ3380
#print axioms cleanupNoZ3380
end ATG.PAResearch.D3380
