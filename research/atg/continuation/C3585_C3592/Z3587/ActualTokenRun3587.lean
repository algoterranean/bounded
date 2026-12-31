import TokenRunSyntax3587
namespace ATG.PAResearch.Z3587
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "push" => Arithmetic.push

include P in
theorem tokenRunReify3587(q b n T start W s ip base k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3378 A P q b n T start s ip W H0 V)(hShape:shapeI2997 M q b n T start W)
 (hp:TokenRun3587 A P q b n T start W s ip base k):
 Frame3378 A P q b n T (pairPos3587 A start k) s ip W (atHead3555 A P H0 3 (pairPos3587 A base k)) V:=by
 obtain ⟨hst,hin,hh,hhb,hother,hcells⟩:=hp
 refine ⟨hst,hin,?_⟩
 intro j hj
 have hHead:leP A (atHead3555 A P H0 3 (pairPos3587 A base k) j) T∧
   (M).bit (headAtI M q b n T (pairPos3587 A start k) j (atHead3555 A P H0 3 (pairPos3587 A base k) j)) W:=by
   by_cases hz:j=num M 3
   · subst j;simpa [atHead3555] using And.intro hh hhb
   · obtain ⟨u,hu,hob,hnb⟩:=hother j hj hz
     obtain ⟨h0,h0b,_⟩:=hBase.2.2 j hj
     obtain ⟨_,_,_,hU⟩:=(hShape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
     have he:u=H0 j:=((hU u hu).mp hob).trans ((hU (H0 j) h0).mp h0b).symm
     subst u;simpa [atHead3555,hz] using And.intro hu hnb
 refine ⟨hHead.1,hHead.2,?_⟩
 intro p hpT
 obtain ⟨hh',hl⟩:=hcells j p hj hpT
 exact (pairTransport3245 A P W W _ _ _ hh' hl).mp ((hBase.2.2 j hj).2.2 p hpT)
include P in
theorem tokenRunRepack3587(q b n T start W s ip base k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3378 A P q b n T start s ip W H0 V)
 (hf:Frame3378 A P q b n T (pairPos3587 A start k) s ip W (atHead3555 A P H0 3 (pairPos3587 A base k)) V):
 TokenRun3587 A P q b n T start W s ip base k:=by
 have hh:=hf.2.2 (num M 3) (tapeLt3370 A P 3 (by decide))
 have hh':leP A (pairPos3587 A base k) T∧
   (M).bit (headAtI M q b n T (pairPos3587 A start k) (num M 3) (pairPos3587 A base k)) W:=by
   simpa [atHead3555] using And.intro hh.1 hh.2.1
 refine ⟨hf.1,hf.2.1,hh'.1,hh'.2,?_,?_⟩
 · intro j hj hz
   have ho:=hBase.2.2 j hj
   refine ⟨H0 j,ho.1,ho.2.1,?_⟩
   simpa [atHead3555,hz] using (hf.2.2 j hj).2.1
 · intro j p hj hp
   exact pairBits3269 A P W W _ _ _ ((hBase.2.2 j hj).2.2 p hp) ((hf.2.2 j hj).2.2 p hp)

-- Literal PA induction through arbitrary internal N equal code tokens
-- (e.g. unary destination 01), actual two rows each, no writes.
include P in
theorem actualTokenRun3587(raw:List Bool)(q b s a0 u v:Nat)
 (n T start ip W F base N:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hs:s<q)(hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M q) (num M b) n T start (num M s) ip W H0 V)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH:H0 (num M 3)=base)(hEnd:leP A (pairPos3587 A start N) T)
 (hRead:∀k,ltP A k N→V (num M 3) (pairPos3587 A base k)=num M u∧
    V (num M 3) (A.succ (pairPos3587 A base k))=num M v)
 (hTable:StdPlainToken3587 raw q b s a0 u v s):
 Frame3378 A P (num M q) (num M b) n T (pairPos3587 A start N) (num M s) ip W
  (atHead3555 A P H0 3 (pairPos3587 A base N)) V:=by
 let q':=num M q
 let b':=num M b
 let s':=num M s
 let ρ:=tokenRunEnv3587 A base N q' b' n T start W s' ip
 have hStart:leP A start T:=by
   apply le_trans A C _ _ _ _ hEnd
   simpa [pairPos3587] using add_ge_left A start (A.add N N)
 have hShape:=hTrace.shape start hStart
 have he:atHead3555 A P H0 3 base=H0:=by rw [←hH];exact pairHeadNoop3587 A P H0 3
 have h0:Frame3378 A P q' b' n T (pairPos3587 A start A.zero) s' ip W
      (atHead3555 A P H0 3 (pairPos3587 A base A.zero)) V:=by
   rw [pairPosZero3587 A P,pairPosZero3587 A P,he];exact hBase
 have hb:feval E (push A.zero ρ) tokenRunGuardD3587:=
   (tokenRunGuardExact3587 A P _ _ _ _ _ _ _ _ _ _ _).mpr
     (fun _=>tokenRunRepack3587 A P q' b' n T start W s' ip base A.zero H0 V hBase h0)
 have hstep(k:A.α)(h:feval E (push k ρ) tokenRunGuardD3587):feval E (push (A.succ k) ρ) tokenRunGuardD3587:=by
   apply (tokenRunGuardExact3587 A P _ _ _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k N:=(succ_le_lt A C _ _).mp hk
   have hPay:leP A (A.succ (A.succ (pairPos3587 A start k))) T:=by
     rw [←pairPosSucc3587 A P]
     exact le_trans A C _ _ _ (pairPosLe3587 A P start _ _ hk) hEnd
   have hp:=(tokenRunGuardExact3587 A P _ _ _ _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hlt)
   have hf:=tokenRunReify3587 A P q' b' n T start W s' ip base k H0 V hBase hShape hp
   obtain ⟨hu,hv⟩:=hRead k hlt
   have hf':=actualPlainToken3587 A P raw q b s a0 u v s n T (pairPos3587 A start k) ip W F (pairPos3587 A base k)
     (atHead3555 A P H0 3 (pairPos3587 A base k)) V hs (by omega) hTrace hf hInput hIp hPay
     (by simp [atHead3555]) hu hv hTable
   rw [←pairPosSucc3587 A P start k,←pairPosSucc3587 A P base k,pairHeadMerge3587 A P] at hf'
   exact tokenRunRepack3587 A P q' b' n T start W s' ip base (A.succ k) H0 V hBase hf'
 have hp:=(tokenRunGuardExact3587 A P _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C tokenRunGuardD3587 ρ hb hstep N) (le_refl A C _)
 exact tokenRunReify3587 A P q' b' n T start W s' ip base N H0 V hBase hShape hp
#print axioms tokenRunReify3587
#print axioms tokenRunRepack3587
#print axioms actualTokenRun3587
end ATG.PAResearch.Z3587
