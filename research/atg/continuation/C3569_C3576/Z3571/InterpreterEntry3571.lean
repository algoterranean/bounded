import DualEntry3571
namespace ATG.PAResearch.Z3571
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def entryTime3571(start a:A.α):A.α:=A.succ (A.add (A.succ start) a)
noncomputable def interpreterV3571(V:A.α→A.α→A.α)(a:A.α):A.α→A.α→A.α:=
 fun j p=>if j=num M 1∧leP A p (A.succ a) then A.zero
          else if j=num M 2∧p=A.zero then num M 2 else V j p
include P in
theorem entryTimeExact3571(start a:A.α):
 entryTime3571 A start a=A.add start (A.add a (num M 2)):=by
 unfold entryTime3571
 rw [numSucc2973 A P 1,numSucc2973 A P 0]
 simp only [show num M 0=A.zero from rfl,(C).addS,(C).add0,succ_add A C,add_assoc A C]
include P in
theorem exactEntryV3571(H:A.α→A.α)(V:A.α→A.α→A.α)(a:A.α)
 (h1:H (num M 1)=A.zero)(h2:H (num M 2)=A.zero):
 entryDualV3571 A P H (eraseV3571 A P (capRightErase3563 A P V a) A.zero a)=interpreterV3571 A P V a:=by
 funext j p
 by_cases hj:j=num M 1
 · subst j
   have hne:num M 1≠num M 2:=by intro h;have hh:=numInj2981 A P h;omega
   by_cases hp:p=A.zero
   · subst p;simp [entryDualV3571,interpreterV3571,h1,zero_le A C]
   · have hpos:ltP A A.zero p:=by
       rcases (le_lt_or_eq A C _ _).mp (zero_le A C p) with h|h
       · exact h
       · exact False.elim (hp h.symm)
     by_cases he:p=A.succ a
     · subst p
       have hle:leP A (A.succ a) (A.succ a):=le_refl A C _
       have hna:¬leP A (A.succ a) a:=lt_not_le A C _ _ (lt_self_succ A C _)
       simp [entryDualV3571,interpreterV3571,h1,hne,hp,eraseV3571,CapErased3571,hna,capRightErase3563,hle]
     · by_cases ha:leP A p a
       · have hle:leP A p (A.succ a):=le_trans A C _ _ _ ha (lt_le A _ _ (lt_self_succ A C _))
         simp [entryDualV3571,interpreterV3571,h1,hne,hp,eraseV3571,CapErased3571,hpos,ha,hle]
       · have hle:¬leP A p (A.succ a):=by
           intro hh;rcases (le_succ_cases A C _ _).mp hh with hh|hh
           · exact ha hh
           · exact he hh
         simp [entryDualV3571,interpreterV3571,h1,hne,hp,eraseV3571,CapErased3571,hpos,ha,hle,capRightErase3563,he]
 · simp [entryDualV3571,interpreterV3571,eraseV3571,CapErased3571,capRightErase3563,hj]
   by_cases h:j=num M 2 <;> simp [h,h2]

include P in
theorem interpreterVFields3571(V:A.α→A.α→A.α)(a:A.α):
 (∀p,leP A p (A.succ a)→interpreterV3571 A P V a (num M 1) p=A.zero)∧
 interpreterV3571 A P V a (num M 2) A.zero=num M 2∧
 (∀p,p≠A.zero→interpreterV3571 A P V a (num M 2) p=V (num M 2) p)∧
 (∀j p,j≠num M 1→j≠num M 2→interpreterV3571 A P V a j p=V j p):=by
 refine ⟨?_,?_,?_,?_⟩
 · intro p hp;simp [interpreterV3571,hp]
 · simp [interpreterV3571,numEq3370 A P]
 · intro p hp;simp [interpreterV3571,numEq3370 A P,hp]
 · intro j p h1 h2;simp [interpreterV3571,h1,h2]

include P in
theorem actualInterpreterEntry3571(raw:List Bool)(n T start W F a:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3370 A P (num M 2202) (num M 12) n T start (num M clearCapEnd3563) W H0 V)
 (hEnd:leP A (entryTime3571 A start a) T)
 (hH1:H0 (num M 1)=A.succ a)(hH2:H0 (num M 2)=A.zero)
 (hLeft:V (num M 1) A.zero=num M 2)
 (hRead:∀h,ltP A A.zero h→leP A h a→V (num M 1) h=num M 1)
 (hRight:V (num M 1) (A.succ a)=num M 2)
 (hTable:OCapRows3563 raw)(hEntry:OEntryRows3571 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (entryTime3571 A start a) (num M interpreterStart3563) W
 (atHead3555 A P (atHead3555 A P H0 1 A.zero) 2 (A.succ A.zero)) (interpreterV3571 A P V a):=by
 let t1:=A.succ start
 let t2:=A.add t1 a
 have ht2:ltP A t2 T:=(succ_le_lt A C _ _).mp hEnd
 have ht1:leP A t1 T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ ht2)
 have hstart:ltP A start T:=(succ_le_lt A C _ _).mp ht1
 have hf1:=actualClearEntry3563 A P raw n T start W F a H0 V hTrace hBase hstart hH1 hRight hTable
 let H1:=atHead3555 A P H0 1 a
 let V1:=capRightErase3563 A P V a
 have h1:H1 (num M 1)=a:=by simp [H1,atHead3555]
 have hRead':∀h,ltP A A.zero h→leP A h a→V1 (num M 1) h=num M 1:=by
   intro h hh ha
   have he:h≠A.succ a:=by intro hx;rw [hx] at ha;exact lt_not_le A C _ _ (lt_self_succ A C _) ha
   simpa [V1,capRightErase3563,he] using hRead h hh ha
 have hf2:=actualEraseAll3571 A P raw n T t1 W F a H1 V1 hTrace hf1 h1 (lt_le A _ _ ht2) hRead' hTable
 let H2:=atHead3555 A P H0 1 A.zero
 have he:atHead3555 A P H1 1 A.zero=H2:=by
   funext j;by_cases hj:j=num M 1 <;> simp [H1,H2,atHead3555,hj]
 rw [he] at hf2
 have h2:H2 (num M 1)=A.zero:=by simp [H2,atHead3555]
 have h2':H2 (num M 2)=A.zero:=by simpa [H2,atHead3555,numEq3370 A P] using hH2
 have hne:A.zero≠A.succ a:=fun he=>lt_irrefl A C _ (he ▸ succ_pos A C a)
 have hn:¬CapErased3571 A P (num M 1) A.zero A.zero a:=fun he=>lt_irrefl A C _ he.2.1
 have hr:eraseV3571 A P V1 A.zero a (num M 1) (H2 (num M 1))=num M 2:=by
   simpa [eraseV3571,h2,hn,V1,capRightErase3563,hne] using hLeft
 have hf3:=actualDualEntry3571 A P raw n T t2 W F H2 (eraseV3571 A P V1 A.zero a) hTrace ht2 hf2 hr hEntry
 rw [h2',exactEntryV3571 A P H2 V a h2 h2'] at hf3
 exact hf3
#print axioms entryTimeExact3571
#print axioms exactEntryV3571
#print axioms interpreterVFields3571
#print axioms actualInterpreterEntry3571
end ATG.PAResearch.Z3571
