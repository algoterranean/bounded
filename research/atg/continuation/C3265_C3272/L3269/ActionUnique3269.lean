import ClockChoice3261
import RowPlan3237
namespace ATG.PAResearch.L3269
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem digitSeparation3269:
    A.zero≠oneA A ∧ A.zero≠num M 2 ∧ oneA A≠num M 2:=by
  rw [numTwo2965 A P]
  exact ⟨Ne.symm (pos_ne_zero A C _ (succ_pos A C _)),Ne.symm (pos_ne_zero A C _ (succ_pos A C _)),
    ((strictPA3085 A P _ _).mpr (lt_self_succ A C (oneA A))).2⟩
include P in
theorem moveUnique3269(old x y a:A.α)(hx:moveI M old x a)(hy:moveI M old y a):x=y:=by
  obtain ⟨h01,h02,h12⟩:=digitSeparation3269 A P
  unfold moveI at hx hy
  rw [scEq3005 A P] at hx hy
  rcases hx with ⟨ha,hx|hx⟩|⟨ha,hx⟩|⟨ha,hx⟩ <;>
    rcases hy with ⟨hb,hy|hy⟩|⟨hb,hy⟩|⟨hb,hy⟩ <;>
    try {exfalso; first | exact h01 (ha.symm.trans hb) | exact h01 (hb.symm.trans ha) | exact h02 (ha.symm.trans hb) | exact h02 (hb.symm.trans ha) | exact h12 (ha.symm.trans hb) | exact h12 (hb.symm.trans ha)}
  · exact hx.2.trans hy.2.symm
  · exact False.elim (pos_ne_zero A C _ (succ_pos A C _) (hy.symm.trans hx.1))
  · exact False.elim (pos_ne_zero A C _ (succ_pos A C _) (hx.symm.trans hy.1))
  · exact (C).inj _ _ (hx.symm.trans hy)
  · exact hx.symm.trans hy
  · exact hx.trans hy.symm
include P in
theorem inputMoveUnique3269(old x y a n:A.α)(hx:inputMoveI M old x a n)(hy:inputMoveI M old y a n):x=y:=by
  obtain ⟨h01,h02,h12⟩:=digitSeparation3269 A P
  unfold inputMoveI at hx hy
  rw [scEq3005 A P] at hx hy
  rcases hx with ⟨ha,hx|hx⟩|⟨ha,hx⟩|⟨ha,hx|hx⟩ <;>
    rcases hy with ⟨hb,hy|hy⟩|⟨hb,hy⟩|⟨hb,hy|hy⟩ <;>
    try {exfalso; first | exact h01 (ha.symm.trans hb) | exact h01 (hb.symm.trans ha) | exact h02 (ha.symm.trans hb) | exact h02 (hb.symm.trans ha) | exact h12 (ha.symm.trans hb) | exact h12 (hb.symm.trans ha)}
  · exact hx.2.trans hy.2.symm
  · exact False.elim (pos_ne_zero A C _ (succ_pos A C _) (hy.symm.trans hx.1))
  · exact False.elim (pos_ne_zero A C _ (succ_pos A C _) (hx.symm.trans hy.1))
  · exact (C).inj _ _ (hx.symm.trans hy)
  · exact hx.symm.trans hy
  · exact hx.2.trans hy.2.symm
  · exact False.elim (hy.1.2 hx.1)
  · exact False.elim (hx.1.2 hy.1)
  · exact hx.2.trans hy.2.symm
include P in
theorem inputSymbolUnique3269(n h x y F:A.α)(hx:inputSymbolI M n h x F)(hy:inputSymbolI M n h y F):x=y:=by
  unfold inputSymbolI at hx hy
  rcases hx with ⟨h0,hx⟩|⟨hN,hx⟩|⟨j,hjn,hjlt,hj,hx|hx⟩ <;>
    rcases hy with ⟨h0',hy⟩|⟨hN',hy⟩|⟨k,hkn,hklt,hk,hy|hy⟩ <;>
    try {exact (by first | exact hx.trans hy.symm | exact hx.2.trans hy.2.symm)}
  all_goals try {exfalso; first
    | exact pos_ne_zero A C _ (succ_pos A C _) (by rw [←scEq3005 A P]; exact hN.symm.trans h0')
    | exact pos_ne_zero A C _ (succ_pos A C _) (by rw [←scEq3005 A P]; exact hN'.symm.trans h0)
    | exact pos_ne_zero A C _ (succ_pos A C _) (by rw [←scEq3005 A P]; exact hj.symm.trans h0')
    | exact pos_ne_zero A C _ (succ_pos A C _) (by rw [←scEq3005 A P]; exact hk.symm.trans h0)
    | exact hjlt.2 ((C).inj _ _ (by simpa only [scEq3005 A P] using hj.symm.trans hN'))
    | exact hklt.2 ((C).inj _ _ (by simpa only [scEq3005 A P] using hk.symm.trans hN))
    | have he:j=k:=(C).inj _ _ (by simpa only [scEq3005 A P] using hj.symm.trans hk)
      subst k;exact hx.1 hy.1
    | have he:j=k:=(C).inj _ _ (by simpa only [scEq3005 A P] using hj.symm.trans hk)
      subst k;exact hy.1 hx.1}
#print axioms digitSeparation3269
#print axioms moveUnique3269
#print axioms inputMoveUnique3269
#print axioms inputSymbolUnique3269
end ATG.PAResearch.L3269
