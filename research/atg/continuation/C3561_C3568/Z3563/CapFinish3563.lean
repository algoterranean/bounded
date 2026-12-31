import ActualCap3563
namespace ATG.PAResearch.Z3563
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def capTime3563(start a:A.α):A.α:=A.succ (A.succ (A.add (A.succ (A.add start a)) a))
noncomputable def capSealedV3563(V:A.α→A.α→A.α)(base a:A.α):A.α→A.α→A.α:=
 fun j p=>if j=num M 4∧p=A.succ (A.add base a) then A.zero
          else if j=num M 4∧p=A.add base a then num M 2
          else capV3563 A P V base a j p
include P in
theorem capSealedBits3563(V:A.α→A.α→A.α)(base a:A.α):
 (∀p,leP A base p→ltP A p (A.add base a)→capSealedV3563 A P V base a (num M 4) p=num M 1)∧
 capSealedV3563 A P V base a (num M 4) (A.add base a)=num M 2∧
 capSealedV3563 A P V base a (num M 4) (A.succ (A.add base a))=A.zero∧
 (∀j p,j≠num M 4→capSealedV3563 A P V base a j p=V j p):=by
 have hn:A.add base a≠A.succ (A.add base a):=fun he=>lt_irrefl A C _ (he ▸ lt_self_succ A C _)
 refine ⟨?_,?_,?_,?_⟩
 · intro p hb hp
   have hne:p≠A.add base a:=fun he=>lt_irrefl A C _ (he ▸ hp)
   have hn':p≠A.succ (A.add base a):=fun he=>lt_irrefl A C _ (he ▸ lt_trans A C _ _ _ hp (lt_self_succ A C _))
   simp [capSealedV3563,hne,hn',capV3563,CapWritten3563,hb,hp]
 · simp [capSealedV3563,hn]
 · simp [capSealedV3563]
 · intro j p hj;simp [capSealedV3563,capV3563,CapWritten3563,hj]
include P in
theorem capTimeExact3563(start a:A.α):capTime3563 A start a=A.add start (A.add (A.add a a) (num M 3)):=by
 unfold capTime3563
 rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0]
 simp only [show num M 0=A.zero from rfl,(C).addS,(C).add0,succ_add A C,add_assoc A C]

include P in
theorem actualCapFinish3563(raw:List Bool)(n T start W F a base:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3370 A P (num M 2202) (num M 12) n T start (num M capBack3555) W H0 V)
 (hH1:H0 (num M 1)=a)(hH4:H0 (num M 4)=base)(hEnd:leP A (capTime3563 A start a) T)
 (hLeft:V (num M 1) A.zero=num M 2)
 (hRead:∀h,ltP A A.zero h→leP A h a→V (num M 1) h=num M 1)
 (hRight:V (num M 1) (A.succ a)=num M 2)
 (hBlank:V (num M 4) (A.succ (A.add base a))=num M 0)
 (hTable:OCapRows3563 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (capTime3563 A start a) (num M clearCapEnd3563) W
   (capHeads3563 A P H0 (A.succ a) (A.add base a)) (capSealedV3563 A P V base a):=by
 let t1:=A.succ (A.add start a)
 let t2:=A.add t1 a
 have ht2:ltP A t2 T:=lt_trans A C _ _ _ (lt_self_succ A C _) ((succ_le_lt A C _ _).mp hEnd)
 have ht1:leP A t1 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ ht2)
 have hf1:=actualCapEntry3563 A P raw n T start W F a H0 V hTrace hBase hH1 ht1 hLeft hRead hTable
 let H1:=atHead3555 A P H0 1 (A.succ A.zero)
 have h1:H1 (num M 1)=A.succ A.zero:=by simp [H1,atHead3555]
 have h4:H1 (num M 4)=base:=by simpa [H1,atHead3555,numEq3370 A P] using hH4
 have hRead':∀k,ltP A k a→V (num M 1) (A.succ k)=num M 1:=by
   intro k hk;exact hRead _ (succ_pos A C _) ((succ_le_lt A C _ _).mpr hk)
 have hf2:=actualCapCopy3563 A P raw n T t1 W F a base H1 V hTrace hf1 h1 h4 (lt_le A _ _ ht2) hRead' hTable
 have hMerge(x y:A.α):capHeads3563 A P H1 x y=capHeads3563 A P H0 x y:=by
   funext j;by_cases h:j=num M 1 <;> by_cases h':j=num M 4 <;> simp [H1,capHeads3563,atHead3555,h,h']
 rw [hMerge] at hf2
 let H2:=capHeads3563 A P H0 (A.succ a) (A.add base a)
 let H3:=capHeads3563 A P H0 (A.succ a) (A.succ (A.add base a))
 let V2:=capV3563 A P V base a
 let V3:=laneV3555 A P H2 V2 4 2 true
 have h12:num M 1≠num M 4:=by intro he;have hh:=numInj2981 A P he;omega
 have hr:V2 (num M 1) (H2 (num M 1))=num M 2:=by simpa [V2,H2,capV3563,CapWritten3563,h12,capHeads3563] using hRight
 have hmS(x:A.α):moveI M x x (num M 1):=Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 have hmR(x:A.α):moveI M x (A.succ x) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
 have hmL(x:A.α):moveI M (A.succ x) x (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 have heMv(m:Nat):laneMoves3555 1 1 4 m=laneMoves3555 4 m 1 1:=by
   funext j;by_cases h:j=1 <;> by_cases h':j=4 <;> simp [laneMoves3555,h,h']
 have hf3:=laneStep3555 A P raw 2202 12 capCopy3563 1 2 stateZero3563 4 2 true (laneMoves3555 4 2 1 1)
   n T t2 W F H2 H3 V2 (by decide) (by decide) (by decide) hTrace ht2 hf2 hr hTable.2.2.2.1
   (fun j _=>by rw [←heMv];exact capHeadMove3563 A P H0 _ _ _ _ 1 2 j (hmS _) (hmR _))
 rw [scEq3005 A P] at hf3
 have hn:A.succ (A.add base a)≠A.add base a:=fun he=>lt_irrefl A C _ (he ▸ lt_self_succ A C _)
 have hn':¬ltP A (A.succ (A.add base a)) (A.add base a):=fun h=>lt_irrefl A C _ (lt_trans A C _ _ _ h (lt_self_succ A C _))
 have hr3:V3 (num M 4) (H3 (num M 4))=num M 0:=by
   simpa [V3,V2,H2,H3,laneV3555,capV3563,CapWritten3563,capHeads3563,numEq3370 A P,hn,hn'] using hBlank
 have hf4:=laneStep3555 A P raw 2202 12 stateZero3563 4 0 clearCapEnd3563 4 0 true (laneMoves3555 4 0 1 1)
   n T (A.succ t2) W F H3 H2 V3 (by decide) (by decide) (by decide) hTrace ((succ_le_lt A C _ _).mp hEnd) hf3 hr3 hTable.2.2.2.2.1
   (fun j _=>by rw [←heMv];exact capHeadMove3563 A P H0 _ _ _ _ 1 0 j (hmS _) (hmL _))
 have hV:laneV3555 A P H3 V3 4 0 true=capSealedV3563 A P V base a:=by
   funext j p
   by_cases hj:j=num M 4
   · subst j
     simp [V3,V2,H3,H2,laneV3555,capSealedV3563,capHeads3563,numEq3370 A P,show num M 0=A.zero from rfl]
   · simp [V3,V2,H3,H2,laneV3555,capSealedV3563,hj]
 rw [scEq3005 A P,hV] at hf4
 exact hf4
#print axioms capSealedBits3563
#print axioms capTimeExact3563
#print axioms actualCapFinish3563
end ATG.PAResearch.Z3563
