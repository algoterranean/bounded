import WipeSyntax3555
namespace ATG.PAResearch.Z3555
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "push" => Arithmetic.push

noncomputable def atHead3555(H0:A.α→A.α)(lane:Nat)(h:A.α):A.α→A.α:=fun j=>if j=num M lane then h else H0 j
noncomputable def wipeV3555(V:A.α→A.α→A.α)(k:A.α):A.α→A.α→A.α:=fun j p=>if Wiped3555 A j p k then A.zero else V j p

include P in
theorem blankBits3555(W adr:A.α)(hp:pairAtI M W adr A.zero):
 ¬(M).bit adr W∧¬(M).bit (sc M adr) W:=by
 rcases hp with h|h|h
 · exact h.2
 · have he:num M 0=num M 1:=h.1.trans (oneNum3370 A P)
   have hbad:=numInj2981 A P he;omega
 · have he:num M 0=num M 2:=h.1
   have hbad:=numInj2981 A P he;omega
include P in
theorem wipeVZero3555(V:A.α→A.α→A.α):wipeV3555 A V A.zero=V:=by
 funext j p
 have h:¬Wiped3555 A j p A.zero:=fun he=>lt_not_le A C _ _ he.2.1 he.2.2
 simp [wipeV3555,h]
include P in
theorem wipeVPatch3555(V:A.α→A.α→A.α)(H0:A.α→A.α)(k:A.α):
 laneV3555 A P (atHead3555 A P H0 0 (A.succ k)) (wipeV3555 A V k) 0 0 true=wipeV3555 A V (A.succ k):=by
 funext j p
 by_cases hj:j=A.zero
 · subst j
   by_cases hp:p=A.succ k
   · subst p
     have h:Wiped3555 A A.zero (A.succ k) (A.succ k):=⟨rfl,succ_pos A C _,le_refl A C _⟩
     simp [laneV3555,atHead3555,wipeV3555,h,show num M 0=A.zero from rfl]
   · by_cases hpos:ltP A A.zero p
     · by_cases hle:leP A p k
       · have h:Wiped3555 A A.zero p k:=⟨rfl,hpos,hle⟩
         have h':Wiped3555 A A.zero p (A.succ k):=⟨rfl,hpos,le_trans A C _ _ _ hle (lt_le A _ _ (lt_self_succ A C _))⟩
         simp [laneV3555,atHead3555,wipeV3555,h,h',hp,show num M 0=A.zero from rfl]
       · have hnot:¬leP A p (A.succ k):=by
           intro h;rcases (le_succ_cases A C _ _).mp h with h'|h'
           · exact hle h'
           · exact hp h'
         have h:¬Wiped3555 A A.zero p k:=fun h=>hle h.2.2
         have h':¬Wiped3555 A A.zero p (A.succ k):=fun h=>hnot h.2.2
         simp [laneV3555,atHead3555,wipeV3555,h,h',hp,show num M 0=A.zero from rfl]
     · have h:¬Wiped3555 A A.zero p k:=fun h=>hpos h.2.1
       have h':¬Wiped3555 A A.zero p (A.succ k):=fun h=>hpos h.2.1
       simp [laneV3555,atHead3555,wipeV3555,h,h',hp,show num M 0=A.zero from rfl]
 · have h:¬Wiped3555 A j p k:=fun he=>hj he.1
   have h':¬Wiped3555 A j p (A.succ k):=fun he=>hj he.1
   simp [laneV3555,wipeV3555,h,h',hj,show num M 0=A.zero from rfl]

include P in
theorem wipeReify3555(q b n T start W k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3370 A P q b n T start (num M wipeData3555) W H0 V)
 (hShape:shapeI2997 M q b n T start W)(hp:WipePacket3555 A P q b n T start W k):
 Frame3370 A P q b n T (A.add start k) (num M wipeData3555) W (atHead3555 A P H0 0 (A.succ k)) (wipeV3555 A V k):=by
 obtain ⟨hst,hin,hk,hkb,hother,hcells⟩:=hp
 refine ⟨hst,hin,?_⟩
 intro j hj
 have hh:leP A (atHead3555 A P H0 0 (A.succ k) j) T∧
   (M).bit (headAtI M q b n T (A.add start k) j (atHead3555 A P H0 0 (A.succ k) j)) W:=by
   by_cases hz:j=A.zero
   · subst j;simpa [atHead3555,show num M 0=A.zero from rfl] using And.intro hk hkb
   · obtain ⟨h,ht,hOld,hNew⟩:=hother j hj hz
     obtain ⟨h0,h0b,_⟩:=hBase.2.2 j hj
     obtain ⟨_,_,_,hu⟩:=(hShape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
     have he:h=H0 j:=((hu h ht).mp hOld).trans ((hu (H0 j) h0).mp h0b).symm
     subst h;simpa [atHead3555,hz,show num M 0=A.zero from rfl] using And.intro ht hNew
 refine ⟨hh.1,hh.2,?_⟩
 intro p hpT
 have hc:=hcells j p hj hpT
 unfold WipeCell3555 at hc
 by_cases he:Wiped3555 A j p k
 · rw [if_pos he] at hc
   have hz:pairAtI M W (cellAtI M q b n T (A.add start k) j p) A.zero:=Or.inl ⟨rfl,hc⟩
   simpa [wipeV3555,he] using hz
 · rw [if_neg he] at hc
   have hOld:=(hBase.2.2 j hj).2.2 p hpT
   have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V j p):=
     (pairTransport3245 A P W W _ _ _ hc.1 hc.2).mp hOld
   simpa [wipeV3555,he] using hNew
include P in
theorem wipeRepack3555(q b n T start W k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3370 A P q b n T start (num M wipeData3555) W H0 V)
 (hf:Frame3370 A P q b n T (A.add start k) (num M wipeData3555) W (atHead3555 A P H0 0 (A.succ k)) (wipeV3555 A V k)):
 WipePacket3555 A P q b n T start W k:=by
 have h0:=hf.2.2 A.zero (tapeLt3370 A P 0 (by decide))
 have hk:leP A (A.succ k) T∧(M).bit (headAtI M q b n T (A.add start k) A.zero (A.succ k)) W:=by
   simpa [atHead3555,show num M 0=A.zero from rfl] using And.intro h0.1 h0.2.1
 refine ⟨hf.1,hf.2.1,hk.1,hk.2,?_,?_⟩
 · intro j hj hz
   have ho:=hBase.2.2 j hj
   refine ⟨H0 j,ho.1,ho.2.1,?_⟩
   simpa [atHead3555,hz,show num M 0=A.zero from rfl] using (hf.2.2 j hj).2.1
 · intro j p hj hp
   unfold WipeCell3555
   by_cases he:Wiped3555 A j p k
   · rw [if_pos he]
     have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) A.zero:=by
       simpa [wipeV3555,he] using (hf.2.2 j hj).2.2 p hp
     exact blankBits3555 A P _ _ hNew
   · rw [if_neg he]
     have hOld:=(hBase.2.2 j hj).2.2 p hp
     have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V j p):=by
       simpa [wipeV3555,he] using (hf.2.2 j hj).2.2 p hp
     exact pairBits3269 A P W W _ _ _ hOld hNew

-- Generic one-lane motion, other heads fixed.
include P in
theorem laneHeadMove3555(H0:A.α→A.α)(lane m j:Nat)(h h':A.α)(hm:moveI M h h' (num M m)):
 moveI M (atHead3555 A P H0 lane h (num M j)) (atHead3555 A P H0 lane h' (num M j))
   (num M (if j=lane then m else 1)):=by
 by_cases he:j=lane
 · subst j;simpa [atHead3555] using hm
 · simp only [atHead3555,numEq3370 A P,he,if_false]
   exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)

include P in
theorem actualWipeAll3555(raw:List Bool)(n T start W F N:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3370 A P (num M 2202) (num M 12) n T start (num M wipeData3555) W H0 V)
 (hH:H0 A.zero=A.succ A.zero)(hEnd:leP A (A.add start N) T)
 (hRead:∀k,ltP A k N→∃tr:Nat,tr<2∧V A.zero (A.succ k)=num M tr)
 (hTable:OCleanupRows3555 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (A.add start N) (num M wipeData3555) W
   (atHead3555 A P H0 0 (A.succ N)) (wipeV3555 A V N):=by
 let q:=num M 2202
 let b:=num M 12
 let ρ:=wipeBoundEnv3555 A q b n T start W N
 have hShape:=hTrace.shape start (le_trans A C _ _ _ (add_ge_left A _ _) hEnd)
 have he:atHead3555 A P H0 0 (A.succ A.zero)=H0:=by
   funext j;by_cases hj:j=A.zero
   · subst j;simp [atHead3555,hH,show num M 0=A.zero from rfl]
   · simp [atHead3555,hj,show num M 0=A.zero from rfl]
 have hf0:Frame3370 A P q b n T (A.add start A.zero) (num M wipeData3555) W
   (atHead3555 A P H0 0 (A.succ A.zero)) (wipeV3555 A V A.zero):=by
   rw [(C).add0,he,wipeVZero3555 A P];exact hBase
 have hb:feval E (push A.zero ρ) wipeGuardD3555:=
   (wipeGuardExact3555 A P _ _ _ _ _ _ _ _).mpr (fun _=>wipeRepack3555 A P q b n T start W A.zero H0 V hBase hf0)
 have hs(k:A.α)(h:feval E (push k ρ) wipeGuardD3555):feval E (push (A.succ k) ρ) wipeGuardD3555:=by
   apply (wipeGuardExact3555 A P _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k N:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hp:=(wipeGuardExact3555 A P _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hlt)
   have hf:=wipeReify3555 A P q b n T start W k H0 V hBase hShape hp
   obtain ⟨tr,htr,hr⟩:=hRead k hlt
   have hn:¬Wiped3555 A A.zero (A.succ k) k:=fun h=>lt_not_le A C _ _ (lt_self_succ A C _) h.2.2
   have hr':wipeV3555 A V k (num M 0) (atHead3555 A P H0 0 (A.succ k) (num M 0))=num M tr:=by
     simpa [wipeV3555,atHead3555,hn,show num M 0=A.zero from rfl] using hr
   have hm:moveI M (A.succ k) (A.succ (A.succ k)) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
   have hf':=laneStep3555 A P raw 2202 12 wipeData3555 0 tr wipeData3555 0 0 true (laneMoves3555 0 2 3 1)
     n T (A.add start k) W F (atHead3555 A P H0 0 (A.succ k)) (atHead3555 A P H0 0 (A.succ (A.succ k))) (wipeV3555 A V k)
     (by decide) (by decide) (by decide) hTrace hi hf hr' (hTable.2.1 tr htr)
     (fun j _=>by simpa [laneMoves3555] using laneHeadMove3555 A P H0 0 2 j _ _ hm)
   rw [scEq3005 A P,←(C).addS,wipeVPatch3555 A P V H0 k] at hf'
   exact wipeRepack3555 A P q b n T start W (A.succ k) H0 V hBase hf'
 have hp:=(wipeGuardExact3555 A P _ _ _ _ _ _ _ _).mp
   (expanded_induction A C wipeGuardD3555 ρ hb hs N) (le_refl A C _)
 exact wipeReify3555 A P q b n T start W N H0 V hBase hShape hp

#print axioms blankBits3555
#print axioms wipeVZero3555
#print axioms wipeVPatch3555
#print axioms wipeReify3555
#print axioms wipeRepack3555
#print axioms laneHeadMove3555
#print axioms actualWipeAll3555
end ATG.PAResearch.Z3555
namespace ATG.PAResearch.Z3555
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "push" => Arithmetic.push

-- Exact same-history rewind at any physical lane, all cells echoed.
def Rewind3555(q b n T start W s J L k h:A.α):Prop:=
 A.add k h=L∧(M).bit (stateAtI M q b n T (A.add start k) s) W∧
 (M).bit (inputAtI M q b n T (A.add start k) A.zero) W∧
 leP A h T∧(M).bit (headAtI M q b n T (A.add start k) J h) W∧
 (∀j,ltP A j (num M 5)→j≠J→∃u,leP A u T∧(M).bit (headAtI M q b n T start j u) W∧
   (M).bit (headAtI M q b n T (A.add start k) j u) W)∧
 ∀j p,ltP A j (num M 5)→leP A p T→PairEcho3547 A P W (cellAtI M q b n T start j p) (cellAtI M q b n T (A.add start k) j p)
-- [h,k,L,J,q,b,n,T,start,W,state], all j then witness u.
def rewindHeadsD3555:DFormula:=.all (.imp (dlt (.var 0) (nTerm3101 5)) (.imp (.neg (.eq (.var 0) (.var 4))) (.ex
 (dand (dle (.var 0) (.var 9))
 (dand (bitD (.var 11) (allHeadT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 1) (.var 0)))
        (bitD (.var 11) (allHeadT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.add (.var 10) (.var 3)) (.var 1) (.var 0))))))))
def rewindCellsD3555:DFormula:=.all (.all (.imp (dlt (.var 1) (nTerm3101 5)) (.imp (dle (.var 0) (.var 9))
 (pairEchoD3547 (.var 11)
   (allCellT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 1) (.var 0))
   (allCellT3539 (.var 6) (.var 7) (.var 8) (.var 9) (.add (.var 10) (.var 3)) (.var 1) (.var 0))))))
def rewindNowT3555:PATerm:=.add (.var 8) (.var 1)
def rewindD3555:DFormula:=
 dand (.eq (.add (.var 1) (.var 0)) (.var 2))
 (dand (bitD (.var 9) (stateT3346 (.var 4) (.var 5) (.var 6) (.var 7) rewindNowT3555 (.var 10)))
 (dand (bitD (.var 9) (inputT3386 (.var 4) (.var 5) (.var 6) (.var 7) rewindNowT3555 .zero))
 (dand (dle (.var 0) (.var 7))
 (dand (bitD (.var 9) (allHeadT3539 (.var 4) (.var 5) (.var 6) (.var 7) rewindNowT3555 (.var 3) (.var 0)))
 (dand rewindHeadsD3555 rewindCellsD3555)))))
def rewindEnv3555(L J q b n T start W s:A.α):A.Env:=fun j=>match j with |0=>L|1=>J|2=>q|3=>b|4=>n|5=>T|6=>start|7=>W|_=>s

include P in
theorem rewindExact3555(q b n T start W s J L k h:A.α):
 feval E (push h (push k (rewindEnv3555 A L J q b n T start W s))) rewindD3555↔
 Rewind3555 A P q b n T start W s J L k h:=by
 unfold rewindD3555 Rewind3555
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,allHeadExact3539 A P,
   Arithmetic.dle_eval E H,rewindNowT3555,Arithmetic.teval,nTermEval3101 A P]
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr
 · unfold rewindHeadsD3555
   change (∀j,feval E _ (dlt _ _)→feval E _ (.neg (.eq _ _))→∃u,feval E _ (dand _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,allHeadExact3539 A P,Arithmetic.teval,nTermEval3101 A P];rfl
 · unfold rewindCellsD3555
   change (∀j p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ (pairEchoD3547 _ _ _))↔_
   simp only [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,pairEchoExact3547 A P,allCellExact3539 A P,Arithmetic.teval,nTermEval3101 A P];rfl
def rewindGuardD3555:DFormula:=.imp (dle (.var 0) (.var 1)) (.ex rewindD3555)
include P in
theorem rewindGuardExact3555(q b n T start W s J L k:A.α):
 feval E (push k (rewindEnv3555 A L J q b n T start W s)) rewindGuardD3555↔
 (leP A k L→∃h,Rewind3555 A P q b n T start W s J L k h):=by
 unfold rewindGuardD3555
 change (feval E _ (dle _ _)→∃h,feval E _ rewindD3555)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro _
 apply exists_congr;intro h;exact rewindExact3555 A P q b n T start W s J L k h

include P in
theorem rewindReify3555(q b n T start W s L k h:A.α)(lane:Nat)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3370 A P q b n T start s W H0 V)(hShape:shapeI2997 M q b n T start W)
 (hp:Rewind3555 A P q b n T start W s (num M lane) L k h):
 Frame3370 A P q b n T (A.add start k) s W (atHead3555 A P H0 lane h) V:=by
 obtain ⟨he,hst,hin,hh,hhb,hother,hcells⟩:=hp
 refine ⟨hst,hin,?_⟩
 intro j hj
 have hHead:leP A (atHead3555 A P H0 lane h j) T∧(M).bit (headAtI M q b n T (A.add start k) j (atHead3555 A P H0 lane h j)) W:=by
   by_cases hz:j=num M lane
   · subst j;simpa [atHead3555] using And.intro hh hhb
   · obtain ⟨u,hu,hob,hnb⟩:=hother j hj hz
     obtain ⟨h0,h0b,_⟩:=hBase.2.2 j hj
     obtain ⟨_,_,_,hU⟩:=(hShape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
     have he':u=H0 j:=((hU u hu).mp hob).trans ((hU (H0 j) h0).mp h0b).symm
     subst u;simpa [atHead3555,hz] using And.intro hu hnb
 refine ⟨hHead.1,hHead.2,?_⟩
 intro p hpT
 obtain ⟨hh',hl⟩:=hcells j p hj hpT
 exact (pairTransport3245 A P W W _ _ _ hh' hl).mp ((hBase.2.2 j hj).2.2 p hpT)

include P in
theorem rewindRepack3555(q b n T start W s L k h:A.α)(lane:Nat)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hLane:lane<5)(he:A.add k h=L)
 (hBase:Frame3370 A P q b n T start s W H0 V)
 (hf:Frame3370 A P q b n T (A.add start k) s W (atHead3555 A P H0 lane h) V):
 Rewind3555 A P q b n T start W s (num M lane) L k h:=by
 have hh:=hf.2.2 (num M lane) (tapeLt3370 A P lane hLane)
 have hh':leP A h T∧(M).bit (headAtI M q b n T (A.add start k) (num M lane) h) W:=by
   simpa [atHead3555] using And.intro hh.1 hh.2.1
 refine ⟨he,hf.1,hf.2.1,hh'.1,hh'.2,?_,?_⟩
 · intro j hj hz
   have ho:=hBase.2.2 j hj
   refine ⟨H0 j,ho.1,ho.2.1,?_⟩
   simpa [atHead3555,hz] using (hf.2.2 j hj).2.1
 · intro j p hj hp
   exact pairBits3269 A P W W _ _ _ ((hBase.2.2 j hj).2.2 p hp) ((hf.2.2 j hj).2.2 p hp)

-- General left scan on an actual historical row. If the selected row
-- writes the same trit back to that lane, complete tape echo is exact.
include P in
theorem actualRewindAll3555(raw:List Bool)(q b s lane:Nat)(patch:Bool)(ok:Nat→Prop)
 (n T start W F L:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hs:s<q)(hLane:lane<5)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3370 A P (num M q) (num M b) n T start (num M s) W H0 V)
 (hH:H0 (num M lane)=L)(hEnd:leP A (A.add start L) T)
 (hRead:∀h,ltP A A.zero h→leP A h L→∃tr:Nat,ok tr∧V (num M lane) h=num M tr)
 (hTable:∀tr,ok tr→StdLaneRow3555 raw q b s lane tr s lane tr patch (fun j=>if j=lane then 0 else 1)):
 Frame3370 A P (num M q) (num M b) n T (A.add start L) (num M s) W (atHead3555 A P H0 lane A.zero) V:=by
 let q':=num M q
 let b':=num M b
 let s':=num M s
 let ρ:=rewindEnv3555 A L (num M lane) q' b' n T start W s'
 have hShape:=hTrace.shape start (le_trans A C _ _ _ (add_ge_left A _ _) hEnd)
 have he:atHead3555 A P H0 lane L=H0:=by
   funext j;by_cases hj:j=num M lane
   · subst j;simp [atHead3555,hH]
   · simp [atHead3555,hj]
 have h0:Frame3370 A P q' b' n T (A.add start A.zero) s' W (atHead3555 A P H0 lane L) V:=by rw [(C).add0,he];exact hBase
 have hb:feval E (push A.zero ρ) rewindGuardD3555:=
   (rewindGuardExact3555 A P _ _ _ _ _ _ _ _ _ _).mpr (fun _=>⟨L,rewindRepack3555 A P q' b' n T start W s' L A.zero L lane H0 V hLane (zero_add A C _) hBase h0⟩)
 have hstep(k:A.α)(h:feval E (push k ρ) rewindGuardD3555):feval E (push (A.succ k) ρ) rewindGuardD3555:=by
   apply (rewindGuardExact3555 A P _ _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨x,hp⟩:=(rewindGuardExact3555 A P _ _ _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hlt)
   have hEq:=hp.1
   have hne:x≠A.zero:=by intro hz;rw [hz,(C).add0] at hEq;rw [hEq] at hlt;exact lt_irrefl A C _ hlt
   obtain ⟨u,hu⟩:=(zero_or_succ A C x).resolve_left hne
   subst x
   have hxL:leP A (A.succ u) L:=by rw [←hEq];exact add_ge_right A C _ _
   obtain ⟨tr,htr,hr⟩:=hRead _ (succ_pos A C _) hxL
   have hf:=rewindReify3555 A P q' b' n T start W s' L k (A.succ u) lane H0 V hBase hShape hp
   have hm:moveI M (A.succ u) u (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
   have hf':=laneStep3555 A P raw q b s lane tr s lane tr patch (fun j=>if j=lane then 0 else 1)
     n T (A.add start k) W F (atHead3555 A P H0 lane (A.succ u)) (atHead3555 A P H0 lane u) V
     hs (by omega) hLane hTrace hi hf (by simpa [atHead3555] using hr) (hTable tr htr)
     (fun j _=>laneHeadMove3555 A P H0 lane 0 j _ _ hm)
   have hV:laneV3555 A P (atHead3555 A P H0 lane (A.succ u)) V lane tr patch=V:=by
     funext j p
     by_cases hj:j=num M lane
     · subst j
       by_cases hpos:p=A.succ u
       · subst p;simp [laneV3555,atHead3555,hr]
       · simp [laneV3555,atHead3555,hpos]
     · simp [laneV3555,hj]
   rw [scEq3005 A P,←(C).addS,hV] at hf'
   have he':A.add (A.succ k) u=L:=by rw [succ_add A C,←(C).addS];exact hEq
   exact ⟨u,rewindRepack3555 A P q' b' n T start W s' L (A.succ k) u lane H0 V hLane he' hBase hf'⟩
 obtain ⟨x,hp⟩:=(rewindGuardExact3555 A P _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C rewindGuardD3555 ρ hb hstep L) (le_refl A C _)
 have hx:x=A.zero:=add_cancel_left A C _ _ L (hp.1.trans ((C).add0 _).symm)
 subst x;exact rewindReify3555 A P q' b' n T start W s' L L A.zero lane H0 V hBase hShape hp

#print axioms rewindExact3555
#print axioms rewindGuardExact3555
#print axioms rewindReify3555
#print axioms rewindRepack3555
#print axioms actualRewindAll3555
end ATG.PAResearch.Z3555
namespace ATG.PAResearch.Z3555
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Complete erased counter: left marker, all binary cells, right marker.
noncomputable def cleanCounterV3555(V:A.α→A.α→A.α)(N:A.α):A.α→A.α→A.α:=fun j p=>
 if j=A.zero∧leP A p (A.succ N) then A.zero else V j p
include P in
theorem cleanCounterExact3555(H0:A.α→A.α)(V:A.α→A.α→A.α)(N:A.α)(hh:H0 A.zero=A.zero):
 laneV3555 A P H0 (wipeV3555 A V (A.succ N)) 0 0 true=cleanCounterV3555 A V N:=by
 funext j p
 by_cases hj:j=A.zero
 · subst j
   by_cases hp:p=A.zero
   · subst p;simp [laneV3555,hh,cleanCounterV3555,show num M 0=A.zero from rfl,zero_le A C]
   · have hpos:ltP A A.zero p:=(strictPA3085 A P _ _).mp ⟨zero_le A C _,Ne.symm hp⟩
     by_cases hle:leP A p (A.succ N)
     · have h:Wiped3555 A A.zero p (A.succ N):=⟨rfl,hpos,hle⟩
       simp [laneV3555,hh,wipeV3555,h,hp,cleanCounterV3555,hle,show num M 0=A.zero from rfl]
     · have h:¬Wiped3555 A A.zero p (A.succ N):=fun he=>hle he.2.2
       simp [laneV3555,hh,wipeV3555,h,hp,cleanCounterV3555,hle,show num M 0=A.zero from rfl]
 · have h:¬Wiped3555 A j p (A.succ N):=fun he=>hj he.1
   simp [laneV3555,wipeV3555,h,hj,cleanCounterV3555,show num M 0=A.zero from rfl]

-- One terminal codeback row moves only cap-source lane1 and lane4
-- (the stage clock) while both original counter and code heads stay.
include P in
theorem capEntryHeads3555(H0:A.α→A.α)(a:A.α)(ha:H0 (num M 1)=A.succ a)(j:Nat):
 moveI M (H0 (num M j))
   (atHead3555 A P (atHead3555 A P H0 1 a) 4 (A.succ (H0 (num M 4))) (num M j))
   (num M (laneMoves3555 1 0 4 2 j)):=by
 by_cases h1:j=1
 · subst j
   rw [ha]
   simp only [atHead3555,numEq3370 A P,laneMoves3555,if_true,if_false,show (1:Nat)≠4 by decide]
   exact Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 · by_cases h4:j=4
   · subst j;simp [atHead3555,laneMoves3555,numEq3370 A P]
     exact Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
   · simp [atHead3555,laneMoves3555,numEq3370 A P,h1,h4]
     exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)

def cleanTime3555(start L:A.α):A.α:=
 A.succ (A.add (A.succ (A.add (A.succ (A.add (A.succ start) (A.succ L))) (A.succ L))) L)
include P in
theorem cleanTimeExact3555(start L:A.α):
 cleanTime3555 A start L=A.add start (A.add (A.add (A.add L L) L) (num M 6)):=by
 unfold cleanTime3555
 rw [numSucc2973 A P 5,numSucc2973 A P 4,numSucc2973 A P 3,numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0]
 simp only [show num M 0=A.zero from rfl,(C).addS,(C).add0,succ_add A C,add_assoc A C]

-- Actual O from prepared completed copy state80 to cap-copy-back state103.
-- No hypothetical intermediate frame; both data wipe and two lane
-- rewinds are literal PA inductions already proved above.
include P in
theorem actualCleanup3555(raw:List Bool)(n T start W F L a:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hInit:Frame3370 A P (num M 2202) (num M 12) n T start (num M wipeRight3555) W H0 V)
 (hPaid:leP A (cleanTime3555 A start L) T)
 (hHead0:H0 A.zero=A.zero)(hHead3:H0 (num M 3)=L)(hCap:H0 (num M 1)=A.succ a)
 (hLeft:V A.zero A.zero=num M 2)(hRight:V A.zero (A.succ (A.succ L))=num M 2)
 (hBits:∀k,ltP A k (A.succ L)→∃tr:Nat,tr<2∧V A.zero (A.succ k)=num M tr)
 (hCodeLeft:V (num M 3) A.zero=num M 2)
 (hCode:∀h,ltP A A.zero h→leP A h L→∃tr:Nat,tr<2∧V (num M 3) h=num M tr)
 (hTable:OCleanupRows3555 raw):
 let Hf:=atHead3555 A P (atHead3555 A P (atHead3555 A P (atHead3555 A P H0 0 A.zero) 3 A.zero) 1 a) 4 (A.succ (H0 (num M 4)))
 Frame3370 A P (num M 2202) (num M 12) n T (cleanTime3555 A start L) (num M capBack3555) W Hf (cleanCounterV3555 A V (A.succ L)):=by
 let N:=A.succ L
 let t1:=A.succ start
 let t2:=A.add t1 N
 let t3:=A.succ t2
 let t4:=A.add t3 N
 let t5:=A.succ t4
 let t6:=A.add t5 L
 have p6:ltP A t6 T:=(succ_le_lt A C _ _).mp hPaid
 have p5:leP A t5 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ p6)
 have p4:ltP A t4 T:=(succ_le_lt A C _ _).mp p5
 have p3:leP A t3 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ p4)
 have p2:ltP A t2 T:=(succ_le_lt A C _ _).mp p3
 have p1:leP A t1 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ p2)
 have p0:ltP A start T:=(succ_le_lt A C _ _).mp p1
 have hmR(x:A.α):moveI M x (A.succ x) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
 have hmL(x:A.α):moveI M (A.succ x) x (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 let H1:=atHead3555 A P H0 0 (A.succ A.zero)
 have he0:atHead3555 A P H0 0 A.zero=H0:=by
   funext j;by_cases hj:j=A.zero <;> simp [atHead3555,hj,hHead0,show num M 0=A.zero from rfl]
 have hf1:=laneStep3555 A P raw 2202 12 wipeRight3555 0 2 wipeData3555 0 0 false (laneMoves3555 0 2 3 1)
   n T start W F H0 H1 V (by decide) (by decide) (by decide) hTrace p0 hInit
   (by simpa [show num M 0=A.zero from rfl,hHead0] using hLeft) hTable.1
   (fun j _=>by simpa [he0,H1,laneMoves3555] using laneHeadMove3555 A P H0 0 2 j A.zero (A.succ A.zero) (hmR _))
 rw [scEq3005 A P] at hf1
 have hf1':Frame3370 A P (num M 2202) (num M 12) n T t1 (num M wipeData3555) W H1 V:=by simpa [t1,laneV3555] using hf1
 have hH1:H1 A.zero=A.succ A.zero:=by simp [H1,atHead3555,show num M 0=A.zero from rfl]
 have hf2:=actualWipeAll3555 A P raw n T t1 W F N H1 V hTrace hf1' hH1 (lt_le A _ _ p2) hBits hTable
 let H2:=atHead3555 A P H0 0 (A.succ N)
 have hMerge(x:A.α):atHead3555 A P H1 0 x=atHead3555 A P H0 0 x:=by
   funext j;by_cases h:j=num M 0 <;> simp [H1,atHead3555,h]
 rw [hMerge] at hf2
 have hn:¬Wiped3555 A A.zero (A.succ N) N:=fun h=>lt_not_le A C _ _ (lt_self_succ A C _) h.2.2
 have hr2:wipeV3555 A V N (num M 0) (H2 (num M 0))=num M 2:=by
   simpa [H2,atHead3555,wipeV3555,hn,N,show num M 0=A.zero from rfl] using hRight
 let H3:=atHead3555 A P H0 0 N
 have hf3:=laneStep3555 A P raw 2202 12 wipeData3555 0 2 wipeBack3555 0 0 true (laneMoves3555 0 0 3 1)
   n T t2 W F H2 H3 (wipeV3555 A V N) (by decide) (by decide) (by decide) hTrace p2 hf2 hr2 hTable.2.2.1
   (fun j _=>by simpa [H2,H3,laneMoves3555] using laneHeadMove3555 A P H0 0 0 j (A.succ N) N (hmL N))
 rw [scEq3005 A P,wipeVPatch3555 A P V H0 N] at hf3
 have hH3:H3 (num M 0)=N:=by simp [H3,atHead3555]
 have hRead3:∀h,ltP A A.zero h→leP A h N→∃tr:Nat,tr=0∧wipeV3555 A V (A.succ N) (num M 0) h=num M tr:=by
   intro h hh hN
   have hw:Wiped3555 A A.zero h (A.succ N):=⟨rfl,hh,le_trans A C _ _ _ hN (lt_le A _ _ (lt_self_succ A C _))⟩
   exact ⟨0,rfl,by simp [wipeV3555,hw,show num M 0=A.zero from rfl]⟩
 have hf4:=actualRewindAll3555 A P raw 2202 12 wipeBack3555 0 true (fun tr=>tr=0)
   n T t3 W F N H3 (wipeV3555 A V (A.succ N)) (by decide) (by decide) hTrace hf3 hH3 (lt_le A _ _ p4) hRead3
   (fun tr he=>by
     subst tr
     have hm:laneMoves3555 0 0 3 1=(fun j=>if j=0 then 0 else 1):=by
       funext j
       by_cases h:j=0 <;> by_cases h3:j=3 <;> simp [laneMoves3555,h,h3]
     rw [←hm]
     exact hTable.2.2.2.1)
 let H4:=atHead3555 A P H0 0 A.zero
 have he4:atHead3555 A P H3 0 A.zero=H4:=by funext j;by_cases hj:j=num M 0 <;> simp [H3,H4,atHead3555,hj]
 rw [he4] at hf4
 have hw0:¬Wiped3555 A A.zero A.zero (A.succ N):=fun h=>lt_irrefl A C _ h.2.1
 have hr4:wipeV3555 A V (A.succ N) (num M 0) (H4 (num M 0))=num M 2:=by
   simpa [H4,atHead3555,wipeV3555,hw0,show num M 0=A.zero from rfl] using hLeft
 have hf5:=laneStep3555 A P raw 2202 12 wipeBack3555 0 2 codeBack3555 0 0 true (fun _=>1)
   n T t4 W F H4 H4 (wipeV3555 A V (A.succ N)) (by decide) (by decide) (by decide) hTrace p4 hf4 hr4 hTable.2.2.2.2.1
   (fun j _=>Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
 rw [scEq3005 A P,cleanCounterExact3555 A P H4 V N (by simp [H4,atHead3555,show num M 0=A.zero from rfl])] at hf5
 let Vc:=cleanCounterV3555 A V N
 have hne3:num M 3≠A.zero:=by intro h;have he:=numInj2981 A P (show num M 3=num M 0 from h);omega
 have hH4:H4 (num M 3)=L:=by simpa [H4,atHead3555,hne3,show num M 0=A.zero from rfl] using hHead3
 have hRead6:∀h,ltP A A.zero h→leP A h L→∃tr:Nat,tr<2∧Vc (num M 3) h=num M tr:=by
   intro h hh hL;obtain ⟨tr,htr,hr⟩:=hCode h hh hL
   exact ⟨tr,htr,by simpa [Vc,cleanCounterV3555,hne3] using hr⟩
 have hf6:=actualRewindAll3555 A P raw 2202 12 codeBack3555 3 false (fun tr=>tr<2)
   n T t5 W F L H4 Vc (by decide) (by decide) hTrace hf5 hH4 (lt_le A _ _ p6) hRead6
   (fun tr he=>by
     have hm:laneMoves3555 3 0 0 1=(fun j=>if j=3 then 0 else 1):=by
       funext j
       by_cases h:j=3 <;> by_cases h0:j=0 <;> simp [laneMoves3555,h,h0]
     rw [←hm]
     simpa [StdLaneRow3555,allWr3555] using hTable.2.2.2.2.2.1 tr he)
 let H6:=atHead3555 A P H4 3 A.zero
 have hr6:Vc (num M 3) (H6 (num M 3))=num M 2:=by simpa [Vc,H6,atHead3555,cleanCounterV3555,hne3] using hCodeLeft
 have hCap6:H6 (num M 1)=A.succ a:=by simpa [H6,H4,atHead3555,numEq3370 A P] using hCap
 have hf7:=laneStep3555 A P raw 2202 12 codeBack3555 3 2 capBack3555 3 0 false (laneMoves3555 1 0 4 2)
   n T t6 W F H6 (atHead3555 A P (atHead3555 A P H6 1 a) 4 (A.succ (H6 (num M 4)))) Vc
   (by decide) (by decide) (by decide) hTrace p6 hf6 hr6 hTable.2.2.2.2.2.2 (fun j _=>capEntryHeads3555 A P H6 a hCap6 j)
 rw [scEq3005 A P] at hf7
 have hH6:H6 (num M 4)=H0 (num M 4):=by simp [H6,H4,atHead3555,numEq3370 A P]
 rw [hH6] at hf7
 simpa [cleanTime3555,t6,t5,t4,t3,t2,t1,N,Vc,H6,H4,laneV3555] using hf7

#print axioms cleanCounterExact3555
#print axioms capEntryHeads3555
#print axioms cleanTimeExact3555
#print axioms actualCleanup3555
end ATG.PAResearch.Z3555
