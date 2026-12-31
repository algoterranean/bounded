import Dispatcher3364
namespace ATG.PAResearch.D3372
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native
open Arithmetic (teval feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C"  =>  core_of_literal_PA A P
local notation "E"  =>  expanded A C
local notation "H" => expanded_base A C
local notation "M"  =>  actual_PA_words A P

structure Outputs3372 (α:Type) where
  d : α
  w0 : α
  w1 : α
  im : α
  m0 : α
  m1 : α
  out : α

def setOut3372(ρ:A.Env)(o:Outputs3372 A.α):A.Env
  | 0 => o.d | 1 => o.w0 | 2 => o.w1 | 3 => o.im
  | 4 => o.m0 | 5 => o.m1 | 6 => o.out
  | i+7 => ρ (i+7)

def tail3372 : PATerm→Prop
  | .var i => 7 ≤ i
  | .zero => True
  | .succ t => tail3372 t
  | .add t s => tail3372 t ∧ tail3372 s
  | .mul t s => tail3372 t ∧ tail3372 s

theorem setOutTail3372(ρ:A.Env)(o:Outputs3372 A.α)(i:Nat)(hi:7 ≤ i):
    setOut3372 A ρ o i=ρ i:=by
  have h:i=(i-7)+7:=by omega
  rw [h];rfl

include P in
theorem tevalTail3372(ρ:A.Env)(o:Outputs3372 A.α)(t:PATerm)(h:tail3372 t):
    teval E (setOut3372 A ρ o) t=teval E ρ t:=by
  induction t with
  | var i => exact setOutTail3372 A ρ o i h
  | zero => rfl
  | succ t ih => exact congrArg (E).succ (ih h)
  | add l r il ir => exact congrArg₂ (E).add (il h.1) (ir h.2)
  | mul l r il ir => exact congrArg₂ (E).mul (il h.1) (ir h.2)

@[simp] theorem nTermTail3372(n:Nat):tail3372 (nTerm3101 n):=by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

@[simp] theorem coeffTail3372(n:Nat):tail3372 (coeffT3356 n):=by
  induction n using Nat.strong_induction_on with
  | h n ih => 
    rw [coeffT3356]
    split
    · trivial
    · rename_i hn
      exact ⟨⟨nTermTail3372 _,ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))⟩,nTermTail3372 _⟩

@[simp] theorem affineTail3372(p:Aff3356)(t:PATerm)(h:tail3372 t):
    tail3372 (affineT3356 p t):=by exact ⟨⟨coeffTail3372 _,h⟩,coeffTail3372 _⟩

@[simp] theorem indexTail3372(side phase:Nat)(q loc:PATerm)(hq:tail3372 q)(h:tail3372 loc):
    tail3372 (indexT3364 side phase q loc):=by exact ⟨affineTail3372 _ _ hq,h⟩

@[simp] theorem scaleTail3372(k c:Nat)(p:PATerm)(hp:tail3372 p):
    tail3372 (scale3364 k c p):=by exact ⟨⟨coeffTail3372 _,hp⟩,coeffTail3372 _⟩
@[simp] theorem stTail3372(side phase rad slot:Nat):tail3372 (st side phase rad slot):=by
  apply indexTail3372
  · simp [tail3372,pT,qT,zT]
  · apply scaleTail3372;simp [tail3372,pT,qT,zT]
@[simp] theorem signTail3372(sign:Nat):tail3372 (termSign sign):=by
  apply affineTail3372;simp [tail3372,pT,qT,zT]
@[simp] theorem clearTail3372(phase side sign:Nat):tail3372 (clearT phase side sign):=by
  apply affineTail3372;simp [tail3372,pT,qT,zT]
@[simp] theorem qrewTail3372(sign:Nat):tail3372 (qrewT sign):=by
  apply affineTail3372;simp [tail3372,pT,qT,zT]
@[simp] theorem arrTail3372(mv:Nat)(d:PATerm)(hd:tail3372 d):tail3372 (arrT mv d):=by
  exact ⟨affineTail3372 _ _ (by simp [tail3372,qT]),hd⟩

-- Exact existence & uniqueness of the seven output fields for a
-- fixed decoded row case and fixed arbitrary internal parameter tail.
-- Destination bound is deliberately a separate predicate.
def Planned3372(ρ:A.Env)(f:DFormula):Prop:=
  ∃o:Outputs3372 A.α,∀u:Outputs3372 A.α,
    feval E (setOut3372 A ρ u) f ↔ u=o

include P in
theorem leafPlanned3372(ρ:A.Env)(d:PATerm)(w v m0 m1:Nat)(hd:tail3372 d):
    Planned3372 A P ρ (outD3364 d w v m0 m1):=by
  refine ⟨⟨teval E ρ d,num M w,num M v,num M 1,num M m0,num M m1,num M 0⟩,?_⟩
  intro u
  rw [outExact3364 A P,tevalTail3372 A P ρ u d hd]
  cases u
  simp [setOut3372,Outputs3372.mk.injEq]

include P in
theorem guardInvariant3372(ρ:A.Env)(o:Outputs3372 A.α)(j n:Nat):
    feval E (setOut3372 A ρ o) (sourceGuard j n) ↔ 
      pairAtI M (ρ 10) (actionAtI M (ρ 8) (ρ 9) (ρ 7) (num M j)) (num M n):=by
  rw [sourceGuardExact3364 A P];rfl

include P in
theorem actionPlanned3372(ρ:A.Env)(j:Nat)(f:Nat→DFormula)
    (hv:∃v,leP A v (num M 2) ∧ pairAtI M (ρ 10) (actionAtI M (ρ 8) (ρ 9) (ρ 7) (num M j)) v)
    (hf:∀n:Nat,n<3→Planned3372 A P ρ (f n)):
    Planned3372 A P ρ (branchAction j f):=by
  obtain ⟨v,hb,ha⟩:=hv
  obtain ⟨n,hn,he⟩:=finiteIndex2973 A P v 2 hb
  have hn':n<3:=by omega
  rw [he] at ha
  obtain ⟨o,ho⟩:=hf n hn'
  refine ⟨o,?_⟩
  intro u
  rw [branchActionExact3364 A P]
  change (∃x:Nat,x<3 ∧ pairAtI M (ρ 10) (actionAtI M (ρ 8) (ρ 9) (ρ 7) (num M j)) (num M x) ∧ 
       feval E (setOut3372 A ρ u) (f x)) ↔ _
  constructor
  · rintro ⟨x,_,hx,hf⟩
    have heq:num M x=num M n:=pairUnique3229 A P _ _ _ _ hx ha
    have hxn:x=n:=numInj2981 A P heq
    subst x
    exact (ho u).mp hf
  · intro hu
    exact ⟨n,hn',ha,(ho u).mpr hu⟩

-- Destination branch of finish/arrival: three exactly disjoint
-- internal possibilities z<q, z=q, z=q+1 under original row guard.
include P in
theorem destCases3372(q z:A.α)(hz:leP A z (A.succ q)):
    ltP A z q∨z=q∨z=A.succ q:=by
  rcases (le_lt_or_eq A C _ _).mp hz with h|h
  · rcases (le_lt_or_eq A C _ _).mp ((lt_succ_le A C _ _).mp h) with hlt|he
    · exact Or.inl hlt
    · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr h)

def destTree3372(z q:PATerm)(f g h:DFormula):DFormula:=
  dor (dand (dlt z q) f)
    (dor (dand (.eq z q) g) (dand (.eq z (.succ q)) h))

include P in
theorem destPlanned3372(ρ:A.Env)(z q:PATerm)(f g h:DFormula)
    (hz:tail3372 z)(hq:tail3372 q)(hb:leP A (teval E ρ z) (A.succ (teval E ρ q)))
    (hf:Planned3372 A P ρ f)(hg:Planned3372 A P ρ g)(hh:Planned3372 A P ρ h):
    Planned3372 A P ρ (destTree3372 z q f g h):=by
  let z0:=teval E ρ z;let q0:=teval E ρ q
  have hsem(u:Outputs3372 A.α):
      feval E (setOut3372 A ρ u) (destTree3372 z q f g h) ↔ 
      (ltP A z0 q0 ∧ feval E (setOut3372 A ρ u) f)∨
      (z0=q0 ∧ feval E (setOut3372 A ρ u) g)∨
      (z0=A.succ q0 ∧ feval E (setOut3372 A ρ u) h):=by
    unfold destTree3372
    simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
    change ((ltP A (teval E (setOut3372 A ρ u) z) (teval E (setOut3372 A ρ u) q) ∧ _)∨
      (teval E (setOut3372 A ρ u) z=teval E (setOut3372 A ρ u) q ∧ _)∨
      (teval E (setOut3372 A ρ u) z=A.succ (teval E (setOut3372 A ρ u) q) ∧ _)) ↔ _
    rw [tevalTail3372 A P ρ u z hz,tevalTail3372 A P ρ u q hq]
  rcases destCases3372 A P q0 z0 hb with hlt|he|he
  · obtain ⟨o,ho⟩:=hf
    have hn:z0≠q0:=fun e =>  (lt_irrefl A C _ (e ▸ hlt))
    have hn':z0≠A.succ q0:=fun e => (lt_not_le A C _ _ hlt) (e ▸ lt_le A _ _ (lt_self_succ A C q0))
    exact ⟨o,fun u => by rw [hsem];simp [hlt,hn,hn',ho u]⟩
  · obtain ⟨o,ho⟩:=hg
    have hn:¬ltP A q0 q0:=lt_irrefl A C _
    have hn':q0≠A.succ q0:=by
      intro h
      have hh:=lt_self_succ A C q0
      rw [←h] at hh
      exact hn hh
    exact ⟨o,fun u=>by rw [hsem];simp [he,hn,hn',ho u]⟩
  · obtain ⟨o,ho⟩:=hh
    have hn:¬ltP A (A.succ q0) q0:=fun hlt=>(lt_not_le A C _ _ hlt) (lt_le A _ _ (lt_self_succ A C q0))
    have hn':A.succ q0≠q0:=by
      intro h
      have hh:=lt_self_succ A C q0
      rw [h] at hh
      exact lt_irrefl A C _ hh
    exact ⟨o,fun u=>by rw [hsem];simp [he,hn,hn',ho u]⟩

#print axioms tevalTail3372
#print axioms leafPlanned3372
#print axioms guardInvariant3372
#print axioms actionPlanned3372
#print axioms destCases3372
#print axioms destPlanned3372
end ATG.PAResearch.D3372
