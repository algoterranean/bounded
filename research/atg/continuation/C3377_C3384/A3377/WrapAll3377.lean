import WrapExact3377
import LocalTotal3372
namespace ATG.PAResearch.A3377
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3356 ATG.PAResearch.D3372
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3353 ATG.PAResearch.A3369
open ATG.TwoSorted
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem numeralLt (i j:Nat)(h:i<j):ltP A (num M i) (num M j):=by
  cases j with
  | zero=>omega
  | succ j=>
    rw [numSucc2973 A P j]
    exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))

include P in
theorem localScanNum (a w v:Nat):
    localScan A P (num M a) (num M w) (num M v)=num M (9*a+3*w+v):=by
  unfold localScan
  rw [←numMul2981 A P,←numMul2981 A P,←numAdd2973 A P,←numAdd2973 A P]
  congr 1
  omega

include P in
theorem localScanBound (a w v:A.α)
    (ha:ltP A a (num M 4))(hw:ltP A w (num M 3))(hv:ltP A v (num M 3)):
    ltP A (localScan A P a w v) (num M 36):=by
  obtain ⟨a',ha',he⟩:=finiteLt3372 A P a 4 ha
  obtain ⟨w',hw',hf⟩:=finiteLt3372 A P w 3 hw
  obtain ⟨v',hv',hg⟩:=finiteLt3372 A P v 3 hv
  rw [he,hf,hg,localScanNum A P]
  exact numeralLt A P _ _ (by omega)

include P in
theorem localScanInject (a w v a' w' v':A.α)
    (ha:ltP A a (num M 4))(hw:ltP A w (num M 3))(hv:ltP A v (num M 3))
    (ha':ltP A a' (num M 4))(hw':ltP A w' (num M 3))(hv':ltP A v' (num M 3))
    (he:localScan A P a w v=localScan A P a' w' v'):a=a'∧w=w'∧v=v':=by
  obtain ⟨a0,ha0,ea⟩:=finiteLt3372 A P a 4 ha
  obtain ⟨w0,hw0,ew⟩:=finiteLt3372 A P w 3 hw
  obtain ⟨v0,hv0,ev⟩:=finiteLt3372 A P v 3 hv
  obtain ⟨a1,ha1,ea'⟩:=finiteLt3372 A P a' 4 ha'
  obtain ⟨w1,hw1,ew'⟩:=finiteLt3372 A P w' 3 hw'
  obtain ⟨v1,hv1,ev'⟩:=finiteLt3372 A P v' 3 hv'
  rw [ea,ew,ev,ea',ew',ev',localScanNum A P,localScanNum A P] at he
  have hh:=numInj2981 A P he
  have h1:a0=a1:=by omega
  have h2:w0=w1:=by omega
  have h3:v0=v1:=by omega
  exact ⟨ea.trans (by rw [h1,←ea']),ew.trans (by rw [h2,←ew']),ev.trans (by rw [h3,←ev'])⟩

include P in
theorem wrapOrdinalUnique (x a w v x' a' w' v':A.α)
    (ha:ltP A a (num M 4))(hw:ltP A w (num M 3))(hv:ltP A v (num M 3))
    (ha':ltP A a' (num M 4))(hw':ltP A w' (num M 3))(hv':ltP A v' (num M 3))
    (he:wrapOrdinal A P x a w v=wrapOrdinal A P x' a' w' v'):
    x=x'∧a=a'∧w=w'∧v=v':=by
  unfold wrapOrdinal at he
  have he':=add_cancel_left A C _ _ _ he
  let t:=A.add (A.mul (num M 36) x) (localScan A P a w v)
  have h1:DivRel A t (num M 36) x (localScan A P a w v):=⟨rfl,localScanBound A P _ _ _ ha hw hv⟩
  have h2:DivRel A t (num M 36) x' (localScan A P a' w' v'):=⟨he',localScanBound A P _ _ _ ha' hw' hv'⟩
  obtain ⟨hx,hs⟩:=div_unique A C _ _ _ _ _ _ h1 h2
  exact ⟨hx,localScanInject A P _ _ _ _ _ _ ha hw hv ha' hw' hv' hs⟩

include P in
theorem wrapCount (q:A.α):
    cnt A P (wrapQ A P q)=A.add (num M 2412) (A.mul (num M 36) (coreCnt A P q)):=by
  unfold cnt wrapQ
  rw [add_mul A C,←numMul2981 A P,mul_comm A C (coreCnt A P q) (num M 36)]

include P in
theorem wrapOrdinalLower (x a w v:A.α):leP A (num M 2412) (wrapOrdinal A P x a w v):=
  add_ge_left A _ _

include P in
theorem wrapQLower (q:A.α):leP A (num M 67) (wrapQ A P q):=add_ge_left A _ _

include P in
theorem locateDynamic (q r:A.α)
    (hr:ltP A r (cnt A P (wrapQ A P q)))(hlo:leP A (num M 2412) r):
    ∃x a w v,r=wrapOrdinal A P x a w v∧ltP A x (coreCnt A P q)∧
      ltP A a (num M 4)∧ltP A w (num M 3)∧ltP A v (num M 3):=by
  obtain ⟨t,ht⟩:=hlo
  have ht':ltP A t (A.mul (num M 36) (coreCnt A P q)):=by
    by_contra hn
    have hh:=add_mono_left A C _ _ (num M 2412) (not_lt_le A C _ _ hn)
    rw [ht,←wrapCount A P q] at hh
    exact (lt_not_le A C _ _ hr) hh
  obtain ⟨x,slot,hx,hs,he,_⟩:=boundedRadix3372 A P t (coreCnt A P q) 36 (by decide) ht'
  let a:=slot/9; let w:=(slot%9)/3; let v:=slot%3
  have ha:a<4:=by dsimp [a];omega
  have hw:w<3:=by dsimp [w];omega
  have hv:v<3:=by dsimp [v];omega
  have hsum:slot=9*a+3*w+v:=by dsimp [a,w,v];omega
  refine ⟨x,num M a,num M w,num M v,?_,hx,numeralLt A P _ _ ha,numeralLt A P _ _ hw,numeralLt A P _ _ hv⟩
  unfold wrapOrdinal
  rw [localScanNum A P,←hsum,←he]
  exact ht.symm

#print axioms numeralLt
#print axioms localScanNum
#print axioms localScanBound
#print axioms localScanInject
#print axioms wrapOrdinalUnique
#print axioms wrapCount
#print axioms wrapOrdinalLower
#print axioms wrapQLower
#print axioms locateDynamic
end ATG.PAResearch.A3377
namespace ATG.PAResearch.A3377
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3356 ATG.PAResearch.D3372
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3353 ATG.PAResearch.A3369
open ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Deterministic literal wrapper route and exact bounds, including the
-- two terminal core signs routed to actual static labels.
include P in
theorem routeTotal (c z:A.α)(hz:leP A z (A.succ c)):
    ∃d out,Route A P c z d out∧leP A d (A.succ (A.add (num M 67) c))∧
      leP A out (num M 2)∧∀d' out',Route A P c z d' out'→d'=d∧out'=out:=by
  rcases destCases3372 A P c z hz with hlt|he|he
  · have hn:z≠c:=fun h=>lt_irrefl A C _ (h ▸ hlt)
    have hn':z≠A.succ c:=fun h=>(lt_not_le A C _ _ hlt) (h ▸ lt_le A _ _ (lt_self_succ A C c))
    have hd:=add_lt_mono_left A C _ _ (num M 67) hlt
    refine ⟨A.add (num M 67) z,A.zero,Or.inl ⟨hlt,rfl,rfl⟩,
       lt_le A _ _ (lt_trans A C _ _ _ hd (lt_self_succ A C _)),zero_le A C _,?_⟩
    intro d' out' h
    rcases h with h|h|h
    · exact ⟨h.2.1,h.2.2⟩
    · exact False.elim (hn h.1)
    · exact False.elim (hn' h.1)
  · subst z
    have hn:c≠A.succ c:=fun h=>lt_irrefl A C _ (h.symm ▸ lt_self_succ A C c)
    refine ⟨num M 13,num M 1,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),?_,numMono2965 A P 1 2 (by decide),?_⟩
    · exact le_trans A C _ _ _ (numMono2965 A P 13 67 (by decide))
        (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))
    · intro d' out' h
      rcases h with h|h|h
      · exact False.elim (lt_irrefl A C _ h.1)
      · exact ⟨h.2.1,h.2.2⟩
      · exact False.elim (hn h.1)
  · subst z
    have hn:A.succ c≠c:=fun h=>lt_irrefl A C _ (h ▸ lt_self_succ A C c)
    refine ⟨num M 24,A.zero,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),?_,zero_le A C _,?_⟩
    · exact le_trans A C _ _ _ (numMono2965 A P 24 67 (by decide))
        (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))
    · intro d' out' h
      rcases h with h|h|h
      · exact False.elim ((lt_not_le A C _ _ h.1) (lt_le A _ _ (lt_self_succ A C c)))
      · exact False.elim (hn h.1)
      · exact ⟨h.2.1,h.2.2⟩

def routeRow (o:RowVals A)(d out:A.α):RowVals A:=
  ⟨d,o.w0,o.w1,o.im,o.m0,o.m1,out⟩

theorem routeRoundtrip (o:RowVals A)(d out:A.α)(h:o.out=A.zero):
    fromWrapped A (routeRow A o d out) o.d=o:=by
  cases o
  simp [routeRow,fromWrapped] at h ⊢
  exact h.symm

include P in
theorem routeActs (o:RowVals A)(d out:A.α)
    (h:∀i:Nat,i<6→leP A (actVal A o i) (num M 2))(ho:leP A out (num M 2)):
    ∀i:Nat,i<6→leP A (actVal A (routeRow A o d out) i) (num M 2):=by
  intro i hi
  interval_cases i
  · exact h 0 (by decide)
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  · exact h 4 (by decide)
  · exact ho

theorem routeRowUnique (o u:RowVals A)(d0 d out:A.α)
    (hCore:fromWrapped A u d0=o)(hd:u.d=d)(ho:u.out=out):
    u=routeRow A o d out:=by
  cases u
  cases o
  simp [fromWrapped,routeRow,RowVals.mk.injEq] at hCore hd ho ⊢
  aesop

include P in
theorem staticRowSmall (o:RowVals A)(r:A.α)(ρ:A.Env)(h:RowRel A P staticRowsD r ρ o):
    ltP A r (num M 2412):=by
  obtain ⟨i,hi,he,_⟩:=(staticRowsExact A P o r ρ).mp h
  rw [he];exact numeralLt A P _ _ hi

include P in
theorem coreRowLarge (o:RowVals A)(r:A.α)(ρ:A.Env)(h:RowRel A P coreWrapD r ρ o):
    leP A (num M 2412) r:=by
  obtain ⟨x,a,w,v,d0,he,_,_,_,_,_,_⟩:=(coreWrapExact A P o r ρ).mp h
  rw [he];exact wrapOrdinalLower A P _ _ _ _

include P in
theorem wrappedLegalUnique (r:A.α)(ρ:A.Env)
    (hQ:ρ 0=wrapQ A P (ρ 2))(hcore:CoreReady A P ρ)
    (hr:ltP A r (cnt A P (ρ 0))):
    LegalUniqueRow A P wrappedRowsD (ρ 0) r ρ:=by
  by_cases hs:ltP A r (num M 2412)
  · have hbound:leP A (num M 67) (ρ 0):=hQ.symm ▸ wrapQLower A P (ρ 2)
    obtain ⟨o,ho,hd,ha,hu⟩:=staticLegalUnique A P (ρ 0) r ρ rfl hbound hs
    refine ⟨o,(wrappedExact A P o r ρ).mpr (Or.inl ho),hd,ha,?_⟩
    intro u h
    rcases (wrappedExact A P u r ρ).mp h with h|h
    · exact hu u h
    · exact False.elim ((lt_not_le A C _ _ hs) (coreRowLarge A P u r ρ h))
  · have hr':ltP A r (cnt A P (wrapQ A P (ρ 2))):=hQ ▸ hr
    obtain ⟨x,a,w,v,he,hx,ha,hw,hv⟩:=locateDynamic A P (ρ 2) r hr' (not_lt_le A C _ _ hs)
    obtain ⟨c,hc,hd,hacts,hout,huniq⟩:=hcore x w v hx hw hv
    obtain ⟨d,out,hroute,hd',ho',hur⟩:=routeTotal A P (coreCnt A P (ρ 2)) c.d hd
    let o:=routeRow A c d out
    have hcoreRel:CoreRel A P ρ x w v (fromWrapped A o c.d):=by
      rw [show fromWrapped A o c.d=c from routeRoundtrip A c d out hout]
      exact hc
    have ho:RowRel A P coreWrapD r ρ o:=(coreWrapExact A P o r ρ).mpr
      ⟨x,a,w,v,c.d,he,hx,ha,hw,hv,hcoreRel,hroute⟩
    refine ⟨o,(wrappedExact A P o r ρ).mpr (Or.inr ho),hQ.symm ▸ hd',routeActs A P c d out hacts ho',?_⟩
    intro u hu
    rcases (wrappedExact A P u r ρ).mp hu with hs'|hdyn
    · exact False.elim (hs (staticRowSmall A P u r ρ hs'))
    · obtain ⟨x',a',w',v',d0,he',hx',ha',hw',hv',hCore,hRoute⟩:=(coreWrapExact A P u r ρ).mp hdyn
      obtain ⟨hxe,hae,hwe,hve⟩:=wrapOrdinalUnique A P _ _ _ _ _ _ _ _ ha hw hv ha' hw' hv' (he.symm.trans he')
      subst x';subst a';subst w';subst v'
      have hCoreEq:=huniq (fromWrapped A u d0) hCore
      have hde:d0=c.d:=congrArg RowVals.d hCoreEq
      rw [hde] at hRoute
      obtain ⟨hUdest,hUout⟩:=hur u.d u.out hRoute
      exact routeRowUnique A c u d0 d out hCoreEq hUdest hUout

include P in
theorem packedWrapped (ρ:A.Env)
    (hQ:ρ 0=wrapQ A P (ρ 2))(hb:ρ 1=(M).length (A.succ (ρ 0)))
    (hcore:CoreReady A P ρ):
    ∃b R W,b=(M).length (A.succ (ρ 0))∧RankLocal3229 A P (ρ 0) b R∧
      Eval M (fun i=>if i=0 then ρ 0 else b) (fun i=>if i=0 then W else R) (staticFormula .search)∧
      (M).length W=A.succ (area A P (ρ 0) b)∧
      (∀r j,ltP A r (cnt A P (ρ 0))→ltP A j (stride A P b)→
       ((M).bit (addr A P (ρ 0) b r j) W↔feval E (Arithmetic.push j (Arithmetic.push r ρ)) (rowBitD wrappedRowsD))):=by
  have hh:=numMono2965 A P 1 67 (by decide)
  rw [numSucc2973 A P 0] at hh
  have hq:leP A (oneA A) (ρ 0):=ATG.PAResearch.L2525.le_trans A C _ _ _ hh (hQ.symm ▸ wrapQLower A P (ρ 2))
  exact packFromRows A P (ρ 0) wrappedRowsD ρ rfl hb hq (fun r hr=>wrappedLegalUnique A P r ρ hQ hcore hr)

#print axioms routeTotal
#print axioms routeRoundtrip
#print axioms routeActs
#print axioms routeRowUnique
#print axioms staticRowSmall
#print axioms coreRowLarge
#print axioms wrappedLegalUnique
#print axioms packedWrapped
end ATG.PAResearch.A3377
