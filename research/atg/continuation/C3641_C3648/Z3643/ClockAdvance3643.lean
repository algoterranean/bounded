import MacroBudget3643
namespace ATG.PAResearch.Z3643
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.Z3579 ATG.PAResearch.Z3635
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 1200000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Exact stage clock tape: x is the last remaining live unit, or the
-- left delimiter when exhausted. consumed + remaining = original cap.
def ClockImage3643(V:A.α→A.α→A.α)(base cap consumed x:A.α):Prop:=
 A.add x consumed=A.add base cap∧leP A base x∧
 V (num M 4) base=num M 2∧V (num M 4) (A.succ (A.add base cap))=num M 2∧
 (∀h,ltP A base h→leP A h x→V (num M 4) h=num M 1)∧
 ∀h,ltP A x h→leP A h (A.add base cap)→V (num M 4) h=A.zero

include P in
theorem clockImageLive3643(V:A.α→A.α→A.α)(base cap consumed x:A.α)
 (h:ClockImage3643 A P V base cap consumed x)(hc:ltP A consumed cap):
 ltP A base x∧V (num M 4) x=num M 1∧
 (∀h,ltP A x h→leP A h (A.add x consumed)→V (num M 4) h=num M 0)∧
 V (num M 4) (A.succ (A.add x consumed))=num M 2:=by
 have hne:x≠base:=by
   intro he;have hh:=h.1;rw [he] at hh
   have eq:=add_cancel_left A C _ _ _ hh
   rw [eq] at hc;exact lt_irrefl A C _ hc
 have hx:ltP A base x:=(strictPA3085 A P _ _).mp ⟨h.2.1,hne.symm⟩
 refine ⟨hx,h.2.2.2.2.1 x hx (le_refl A C _),?_,?_⟩
 · intro j hj hj';change V (num M 4) j=A.zero
   exact h.2.2.2.2.2 j hj (h.1 ▸ hj')
 · rw [h.1];exact h.2.2.2.1

include P in
theorem clockImageAdvance3643(V V':A.α→A.α→A.α)(base cap consumed x:A.α)
 (h:ClockImage3643 A P V base cap consumed x)(hc:ltP A consumed cap)
 (hBelow:∀p,leP A p (A.succ (A.add x consumed))→
   V' (num M 4) p=spentClockV3579 A P V x (num M 4) p):
 ∃x',x=A.succ x'∧ClockImage3643 A P V' base cap (A.succ consumed) x':=by
 have hx:ltP A base x:=(clockImageLive3643 A P V base cap consumed x h hc).1
 have hNz:x≠A.zero:=fun he=>lt_not_le A C _ _ (he ▸ hx) (zero_le A C _)
 obtain ⟨x',hEq⟩:=(zero_or_succ A C x).resolve_left hNz
 have hbase:leP A base x':=by rw [hEq] at hx;exact (lt_succ_le A C _ _).mp hx
 have hSum:A.add x' (A.succ consumed)=A.add base cap:=by
   rw [(C).addS,←succ_add A C,←hEq];exact h.1
 have hB:leP A base (A.succ (A.add x consumed)):=le_trans A C _ _ _ h.2.1
   (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))
 have hLeft:V' (num M 4) base=num M 2:=by
   rw [hBelow _ hB];have hn:base≠x:=fun he=>lt_irrefl A C _ (he ▸ hx)
   simpa [spentClockV3579,hn] using h.2.2.1
 have hRight:V' (num M 4) (A.succ (A.add base cap))=num M 2:=by
   rw [←h.1,hBelow _ (le_refl A C _)]
   have hn:A.succ (A.add x consumed)≠x:=fun he=>lt_irrefl A C _ (he ▸ le_lt_trans A C _ _ _ (add_ge_left A _ _) (lt_self_succ A C _))
   have hn':A.succ (A.add base cap)≠x:=by rwa [←h.1]
   simpa [spentClockV3579,hn,hn',h.1] using h.2.2.2.1
 refine ⟨x',hEq,hSum,hbase,hLeft,hRight,?_,?_⟩
 · intro p hp hp'
   have hlt:ltP A p x:=by rw [hEq];exact (lt_succ_le A C _ _).mpr hp'
   have hn:p≠x:=fun he=>lt_irrefl A C _ (he ▸ hlt)
   have hb:leP A p (A.succ (A.add x consumed)):=le_trans A C _ _ _ (lt_le A _ _ hlt)
     (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))
   rw [hBelow _ hb];simpa [spentClockV3579,hn] using h.2.2.2.2.1 p hp (lt_le A _ _ hlt)
 · intro p hp hle
   have hb:leP A p (A.succ (A.add x consumed)):=by rw [h.1];exact le_trans A C _ _ _ hle (lt_le A _ _ (lt_self_succ A C _))
   rw [hBelow _ hb]
   by_cases he:p=x
   · subst p;simp [spentClockV3579]
   · have hlt:ltP A x p:=by
       have hle':leP A x p:=by rw [hEq];exact (succ_le_lt A C _ _).mpr hp
       exact (strictPA3085 A P _ _).mp ⟨hle',Ne.symm he⟩
     simpa [spentClockV3579,he] using h.2.2.2.2.2 p hlt hle
#print axioms clockImageLive3643
#print axioms clockImageAdvance3643
end ATG.PAResearch.Z3643
