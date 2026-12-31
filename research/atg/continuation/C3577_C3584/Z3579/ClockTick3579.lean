import ClockRows3579
namespace ATG.PAResearch.Z3579
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def tickTime3579(start k:A.α):A.α:=A.succ (A.add (A.succ (A.add (A.succ start) k)) k)
noncomputable def spentClockV3579(V:A.α→A.α→A.α)(x:A.α):A.α→A.α→A.α:=
 fun j p=>if j=num M 4∧p=x then A.zero else V j p
include P in
theorem tickTimeExact3579(start k:A.α):
 tickTime3579 A start k=A.add start (A.add (A.add k k) (num M 3)):=by
 unfold tickTime3579
 rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0]
 simp only [show num M 0=A.zero from rfl,(C).addS,(C).add0,succ_add A C,add_assoc A C]

include P in
theorem leftClockRange3579(x k j h:A.α)(hj:ltP A j k)(he:A.add j h=A.add x k):
 ltP A x h∧leP A h (A.add x k):=by
 refine ⟨?_,?_⟩
 · by_contra hn
   have hh:=not_lt_le A C _ _ hn
   have hlt:ltP A (A.add j h) (A.add x k):=le_lt_trans A C _ _ _
     (add_mono_left A C h x j hh) (by rw [add_comm A C j x];exact add_lt_mono_left A C _ _ x hj)
   rw [he] at hlt;exact lt_irrefl A C _ hlt
 · rw [←he];exact add_ge_right A C _ _
include P in
theorem rightClockRange3579(x k j h:A.α)(hj:ltP A j k)(he:A.add (A.succ x) j=h):
 ltP A x h∧leP A h (A.add x k):=by
 rw [←he,succ_add A C,←(C).addS]
 refine ⟨?_,add_mono_left A C _ _ x ((succ_le_lt A C _ _).mpr hj)⟩
 rw [(C).addS]
 exact le_lt_trans A C _ _ _ (add_ge_left A _ _) (lt_self_succ A C _)

-- One genuine bounded clock tick from START182 to statecheck229,
-- for an arbitrary source input head, arbitrary previous source state
-- unary contents and already consumed clock suffix length k.
include P in
theorem actualClockTick3579(raw:List Bool)(a0:Nat)(n T start ip W F x k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M interpreterStart3563) ip W H0 V)
 (ha:a0≤3)(hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hPay:leP A (tickTime3579 A start k) T)
 (hHead:H0 (num M 4)=A.succ (A.add x k))(hCode:V (num M 3) (H0 (num M 3))=num M 2)
 (hSep:V (num M 4) (A.succ (A.add x k))=num M 2)
 (hLive:V (num M 4) x=num M 1)
 (hZero:∀h,ltP A x h→leP A h (A.add x k)→V (num M 4) h=num M 0)
 (hTable:OClockRows3579 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (tickTime3579 A start k) (num M stateCheck3579) ip W
  (atHead3555 A P (atHead3555 A P H0 4 (A.succ (A.succ (A.add x k)))) 3 (A.succ (H0 (num M 3))))
  (spentClockV3579 A P V x):=by
 let L:=A.add x k
 let S:=A.succ L
 let t1:=A.succ start
 let t2:=A.add t1 k
 let t3:=A.succ t2
 let t4:=A.add t3 k
 have p4:ltP A t4 T:=(succ_le_lt A C _ _).mp hPay
 have p3:leP A t3 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ p4)
 have p2:ltP A t2 T:=(succ_le_lt A C _ _).mp p3
 have p1:leP A t1 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ p2)
 have p0:ltP A start T:=(succ_le_lt A C _ _).mp p1
 have heH:atHead3555 A P H0 4 S=H0:=by
   funext j;by_cases hj:j=num M 4 <;> simp [atHead3555,hj,hHead,S,L]
 have hmL(y:A.α):moveI M (A.succ y) y (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 have hmR(y:A.α):moveI M y (A.succ y) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
 let H1:=atHead3555 A P H0 4 L
 have hf1:=laneStep3579 A P raw 2202 12 interpreterStart3563 a0 4 2 clock3579 4 0 false (clockMove3579 0)
   n T start ip W F H0 H1 V (by decide) (by decide) (by decide) hTrace p0 hBase hInput hIp (by rw [hHead];exact hSep)
   (hTable.1 a0 2 ha (by decide))
   (fun j _=>by simpa [heH,H1,clockMove3579,S] using laneHeadMove3555 A P H0 4 0 j S L (hmL L))
 have hf1':Frame3378 A P (num M 2202) (num M 12) n T t1 (num M clock3579) ip W H1 V:=by
   simpa [t1,scEq3005 A P,laneV3555] using hf1
 have hReadL:∀j h,ltP A j k→A.add j h=L→h≠A.zero∧V (num M 4) h=num M 0:=by
   intro j h hj he
   obtain ⟨h1,h2⟩:=leftClockRange3579 A P x k j h hj he
   exact ⟨fun hz=>lt_not_le A C _ _ h1 (by rw [hz];exact zero_le A C _),hZero h h1 h2⟩
 have hf2:=actualClockScan3579 A P false raw 2202 12 clock3579 a0 n T t1 ip W F L k x H1 V
   (by decide) hTrace hf1' hInput hIp (by simp [H1,atHead3555]) (lt_le A _ _ p2)
   (add_comm A C _ _) hReadL (hTable.2.1 a0 ha)
 let H2:=atHead3555 A P H0 4 x
 have hMerge(y:A.α):atHead3555 A P H1 4 y=atHead3555 A P H0 4 y:=by
   funext j;by_cases hj:j=num M 4 <;> simp [H1,atHead3555,hj]
 rw [hMerge] at hf2
 let H3:=atHead3555 A P H0 4 (A.succ x)
 let V1:=spentClockV3579 A P V x
 have hf3:=laneStep3579 A P raw 2202 12 clock3579 a0 4 1 clockBack3579 4 0 true (clockMove3579 2)
   n T t2 ip W F H2 H3 V (by decide) (by decide) (by decide) hTrace p2 hf2 hInput hIp
   (by simpa [H2,atHead3555] using hLive) (hTable.2.2.1 a0 ha)
   (fun j _=>laneHeadMove3555 A P H0 4 2 j x (A.succ x) (hmR x))
 have hv:laneV3555 A P H2 V 4 0 true=V1:=by
   funext j p;by_cases hj:j=num M 4
   · subst j;simp [H2,V1,spentClockV3579,laneV3555,atHead3555,show num M 0=A.zero from rfl]
   · simp [H2,V1,spentClockV3579,laneV3555,hj]
 rw [scEq3005 A P,hv] at hf3
 have hTarget:A.add (A.succ x) k=S:=by simp [S,L,succ_add A C]
 have hReadR:∀j h,ltP A j k→A.add (A.succ x) j=h→True∧V1 (num M 4) h=num M 0:=by
   intro j h hj he
   obtain ⟨h1,h2⟩:=rightClockRange3579 A P x k j h hj he
   have hn:h≠x:=fun hz=>lt_irrefl A C _ (hz ▸ h1)
   exact ⟨True.intro,by simpa [V1,spentClockV3579,hn] using hZero h h1 h2⟩
 have hf4:=actualClockScan3579 A P true raw 2202 12 clockBack3579 a0 n T t3 ip W F (A.succ x) k S H3 V1
   (by decide) hTrace hf3 hInput hIp (by simp [H3,atHead3555]) (lt_le A _ _ p4) hTarget hReadR (hTable.2.2.2.1 a0 ha)
 have hMerge'(y:A.α):atHead3555 A P H3 4 y=atHead3555 A P H0 4 y:=by
   funext j;by_cases hj:j=num M 4 <;> simp [H3,atHead3555,hj]
 rw [hMerge'] at hf4
 let H4:=atHead3555 A P H0 4 S
 have hr3:V1 (num M 3) (H4 (num M 3))=num M 2:=by
   simpa [V1,H4,spentClockV3579,atHead3555,numEq3370 A P] using hCode
 have hn:S≠x:=by
   intro he
   have hl:ltP A x S:=le_lt_trans A C _ _ _ (add_ge_left A _ _) (lt_self_succ A C _)
   rw [he] at hl;exact lt_irrefl A C _ hl
 have hr4:V1 (num M 4) (H4 (num M 4))=num M 2:=by
   simpa [V1,H4,spentClockV3579,atHead3555,hn] using hSep
 have hf5:=actualClockExit3579 A P raw a0 n T t4 ip W F H4 V1 hTrace p4 hf4 ha hInput hIp hr3 hr4 hTable
 have heF:atHead3555 A P (atHead3555 A P H4 3 (A.succ (H4 (num M 3)))) 4 (A.succ (H4 (num M 4)))=
   atHead3555 A P (atHead3555 A P H0 4 (A.succ S)) 3 (A.succ (H0 (num M 3))):=by
   funext j;by_cases h3:j=num M 3 <;> by_cases h4:j=num M 4 <;> simp [H4,atHead3555,h3,h4,numEq3370 A P]
 rw [heF] at hf5
 exact hf5
#print axioms tickTimeExact3579
#print axioms leftClockRange3579
#print axioms rightClockRange3579
#print axioms actualClockTick3579
end ATG.PAResearch.Z3579
