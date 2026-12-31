import ActionCells3627
namespace ATG.PAResearch.Z3627
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.Z3379 ATG.PAResearch.Z3555 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 1600000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Source output is raw little-indexed bits after physical delimiter2.
-- The full tails (not just source capacity) are tracked as blank for
-- subsequent unbounded physical history coordinates.
def SourceOutMap3627(q b n U i old J:A.α)(V:A.α→A.α→A.α):Prop:=
 (M).bit (sOutLen M q b n U i old) J∧leP A old U∧
 V (num M 2) A.zero=num M 2∧
 (∀j,ltP A j old→V (num M 2) (A.succ j)=(if (M).bit (sOutBit M q b n U i j) J then num M 1 else A.zero))∧
 ∀j,leP A old j→V (num M 2) (A.succ j)=A.zero

include P in
theorem sourceOutFrame3627(q b n U i old new J base S N d new0 new1:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)(val:Nat→Nat)
 (hBase:SourceOutMap3627 A P q b n U i old J V)
 (hHead:H (num M 2)=A.succ old)
 (hnew:leP A new U)(hBit:(M).bit (sOutLen M q b n U (sc M i) new) J)
 (hval:val 5≤2)
 (hMove:(val 5=0∧new=old)∨(0<val 5∧new=sc M old∧((M).bit (sOutBit M q b n U (sc M i) old) J↔val 5=2)))
 (hPre:∀j,leP A j U→ltI M j old→((M).bit (sOutBit M q b n U i j) J↔(M).bit (sOutBit M q b n U (sc M i) j) J)):
 let HH:=actHeads3627 A P H base S new0 new1 (A.succ new)
 let VV:=actVAt3595 A P HH (selectedPrepV3603 A P V S N d) val 6
 SourceOutMap3627 A P q b n U (sc M i) new J VV:=by
 dsimp only
 obtain ⟨_,hold,hMark,hOld,hTail⟩:=hBase
 have hp(p:A.α):actVAt3595 A P (actHeads3627 A P H base S new0 new1 (A.succ new)) (selectedPrepV3603 A P V S N d) val 6 (num M 2) p=
  if 0<val 5∧p=A.succ old then num M (val 5-1) else V (num M 2) p:=by
   rw [finalActOutput3627 A P,selectedPrepWork3627 A P V S N d p 2 (by decide),hHead]
 refine ⟨hBit,hnew,?_,?_,?_⟩
 · rw [hp];have hn:A.zero≠A.succ old:=fun he=>lt_not_le A C _ _ (lt_self_succ A C old) (by rw [←he];exact zero_le A C _)
   simp [hn,hMark]
 · intro j hj
   rw [hp]
   by_cases h:j=old
   · subst j
     rcases hMove with ⟨_,he⟩|⟨hpos,he,hv⟩
     · rw [he] at hj;exact False.elim (lt_irrefl A C _ hj)
     · rw [if_pos ⟨hpos,rfl⟩]
       have ha:val 5=1∨val 5=2:=by omega
       rcases ha with h1|h2
       · rw [h1] at hv ⊢;simp [hv,show num M 0=A.zero from rfl]
       · rw [h2] at hv ⊢;simp [hv]
   · have hjold:ltP A j old:=by
       rcases hMove with ⟨_,he⟩|⟨_,he,_⟩
       · rwa [he] at hj
       · rw [he,scEq3005 A P] at hj
         exact (strictPA3085 A P _ _).mp ⟨(lt_succ_le A C _ _).mp hj,h⟩
     have hn:A.succ j≠A.succ old:=fun he=>h ((C).inj _ _ he)
     rw [if_neg (fun he=>hn he.2),hOld j hjold]
     have he:=hPre j (le_trans A C _ _ _ (lt_le A _ _ hjold) hold) ((strictPA3085 A P _ _).mpr hjold)
     simp [he]
 · intro j hj;rw [hp]
   rcases hMove with ⟨hz,he⟩|⟨hpos,he,_⟩
   · rw [he] at hj;simp [hz,hTail j hj]
   · rw [he,scEq3005 A P] at hj
     have hlt:ltP A old j:=(succ_le_lt A C _ _).mp hj
     have hn:A.succ j≠A.succ old:=fun he=>lt_irrefl A C _ (((C).inj _ _ he) ▸ hlt)
     simp [hn,hTail j (lt_le A _ _ hlt)]
#print axioms sourceOutFrame3627
end ATG.PAResearch.Z3627
