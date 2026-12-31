import EchoSyntax3539
namespace ATG.PAResearch.Z3539
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.D3468
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "push" => Arithmetic.push

include P in
theorem echoReify3539(q b n T start W s0 s k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hInit:Frame3370 A P q b n T start s0 W H0 V)(hShape:shapeI2997 M q b n T start W)
 (hEcho:Echo3539 A P q b n T start W s k):
 Frame3370 A P q b n T (A.add start k) s W (echoH3539 A H0 k) V:=by
 refine ⟨hEcho.1,hEcho.2.1,?_⟩
 intro j hj
 obtain ⟨h,hT,hbit,hT',hbit'⟩:=hEcho.2.2.1 j hj
 obtain ⟨ho,hob,hcells⟩:=hInit.2.2 j hj
 obtain ⟨_,_,_,hu⟩:=(hShape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
 have he:h=H0 j:=((hu h hT).mp hbit).trans ((hu (H0 j) ho).mp hob).symm
 subst h
 refine ⟨hT',hbit',?_⟩
 intro p hp
 obtain ⟨hH,hL⟩:=hEcho.2.2.2 j p hj hp
 exact (pairTransport3245 A P W W _ _ _ hH hL).mp (hcells p hp)

include P in
theorem echoRepack3539(q b n T start W s0 s k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hInit:Frame3370 A P q b n T start s0 W H0 V)
 (hFrame:Frame3370 A P q b n T (A.add start k) s W (echoH3539 A H0 k) V):
 Echo3539 A P q b n T start W s k:=by
 refine ⟨hFrame.1,hFrame.2.1,?_,?_⟩
 · intro j hj
   have ho:=hInit.2.2 j hj
   have hn:=hFrame.2.2 j hj
   exact ⟨H0 j,ho.1,ho.2.1,hn.1,hn.2.1⟩
 · intro j p hj hp
   exact pairBits3269 A P W W _ _ _ ((hInit.2.2 j hj).2.2 p hp) ((hFrame.2.2 j hj).2.2 p hp)

include P in
theorem echoMove3539(H0:A.α→A.α)(k:A.α)(j:Nat):
 moveI M (echoH3539 A H0 k (num M j)) (echoH3539 A H0 (A.succ k) (num M j)) (num M (copyMv3539 2 1 j)):=by
 by_cases hz:j=0
 · subst j
   simp only [echoH3539,copyMv3539,show num M 0=A.zero from rfl,if_true]
   change moveI M (A.add (H0 A.zero) k) (A.add (H0 A.zero) (A.succ k)) (num M 2)
   exact Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P,(C).addS]⟩)
 · have hne:num M j≠A.zero:=by intro he;exact hz (numInj2981 A P (show num M j=num M 0 from he))
   have hmv:copyMv3539 2 1 j=1:=by by_cases h3:j=3 <;> simp [copyMv3539,hz,h3]
   rw [hmv]
   simp only [echoH3539,hne,if_false]
   exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)

def echoTrimMap3539:TS:=fun j=>match j with |0=>.var 0|1=>.var 1|2=>.var 2|3=>.var 3|4=>.var 4|5=>.var 5|6=>.var 6|_=>.var 7
def echoGuardD3539:DFormula:=.imp (dle (.var 0) (.var 8)) (substF echoTrimMap3539 echoD3539)
def echoBoundEnv3539(q b n T start W s L:A.α):A.Env:=fun j=>match j with |0=>q|1=>b|2=>n|3=>T|4=>start|5=>W|6=>s|_=>L
include P in
theorem echoGuardExact3539(q b n T start W s L k:A.α):
 feval E (push k (echoBoundEnv3539 A q b n T start W s L)) echoGuardD3539↔
 (leP A k L→Echo3539 A P q b n T start W s k):=by
 unfold echoGuardD3539
 change (feval E _ (dle _ _)→feval E _ (substF echoTrimMap3539 echoD3539))↔_
 rw [Arithmetic.dle_eval E (expanded_base A C)]
 change (leP A k L→feval E _ (substF echoTrimMap3539 echoD3539))↔_
 apply imp_congr_right;intro _
 rw [Arithmetic.substF_eval]
 have he:Arithmetic.envT E (push k (echoBoundEnv3539 A q b n T start W s L)) echoTrimMap3539=push k (echoEnv3539 A q b n T start W s):=by
   funext j;rcases j with _|_|_|_|_|_|_|j <;> rfl
 rw [he];exact echoExact3539 A P q b n T start W s k

-- Internally many eend steps, without assuming all intermediate frames.
include P in
theorem eendAll3539(raw:List Bool)(n T start W F L:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hInit:Frame3370 A P (num M 2202) (num M 12) n T start (num M eend3539) W H0 V)
 (hEnd:leP A (A.add start L) T)
 (hRead:∀k,ltP A k L→∃tr:Nat,tr<2∧V A.zero (A.add (H0 A.zero) k)=num M tr)
 (hTable:OCopyRows3539 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (A.add start L) (num M eend3539) W (echoH3539 A H0 L) V:=by
 let q:=num M 2202
 let b:=num M 12
 let s:=num M eend3539
 let ρ:=echoBoundEnv3539 A q b n T start W s L
 have hStart:leP A start T:=le_trans A C _ _ _ (add_ge_left A _ _) hEnd
 have hShape:=hTrace.shape start hStart
 have he:echoH3539 A H0 A.zero=H0:=by funext j;by_cases h:j=A.zero <;> simp [echoH3539,h,(C).add0]
 have hzero:Frame3370 A P q b n T (A.add start A.zero) s W (echoH3539 A H0 A.zero) V:=by rw [he,(C).add0];exact hInit
 have hb:feval E (push A.zero ρ) echoGuardD3539:=
   (echoGuardExact3539 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>echoRepack3539 A P q b n T start W s s A.zero H0 V hInit hzero)
 have hs(k:A.α)(h:feval E (push k ρ) echoGuardD3539):feval E (push (A.succ k) ρ) echoGuardD3539:=by
   apply (echoGuardExact3539 A P _ _ _ _ _ _ _ _ _).mpr
   intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hEcho:=(echoGuardExact3539 A P _ _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hlt)
   have hf:=echoReify3539 A P q b n T start W s s k H0 V hInit hShape hEcho
   obtain ⟨tr,htr,hr⟩:=hRead k hlt
   have hf':=copyStep3539 A P raw 2202 12 eend3539 tr eend3539 0 2 1 false n T (A.add start k) W F
     (echoH3539 A H0 k) (echoH3539 A H0 (A.succ k)) V (by decide) (by decide) hTrace hi hf
     (by simpa [echoH3539,show num M 0=A.zero from rfl] using hr) (hTable.1 tr htr) (fun j _=>echoMove3539 A P H0 k j)
   rw [scEq3005 A P,←(C).addS] at hf'
   exact echoRepack3539 A P q b n T start W s s (A.succ k) H0 V hInit (by simpa [copyV3539] using hf')
 have hlast:=(echoGuardExact3539 A P _ _ _ _ _ _ _ _ _).mp (expanded_induction A C echoGuardD3539 ρ hb hs L) (le_refl A C _)
 exact echoReify3539 A P q b n T start W s s L H0 V hInit hShape hlast
#print axioms echoReify3539
#print axioms echoRepack3539
#print axioms echoMove3539
#print axioms echoGuardExact3539
#print axioms eendAll3539
end ATG.PAResearch.Z3539
