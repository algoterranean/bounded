import DynamicWork2957
import TapeTrit2949
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Link the independently represented actual tape word into the literal
-- historical packed trace. Every bit uses the actual dynCell address.
def linkedTape2957(q b n T row x c W:A.α):Prop:=
  ∀p,leP A p T→
    (((M).bit (cellAtI M q b n T row A.zero p) W↔
      tapeBitSpec2949 A P x n c (prependBit A p A.zero))∧
    ((M).bit (sc M (cellAtI M q b n T row A.zero p)) W↔
      tapeBitSpec2949 A P x n c (prependBit A p (oneA A))))

include P in
theorem originBlank2957(x n c r:A.α)(hr:r=A.zero∨r=oneA A):
    ¬tapeBitSpec2949 A P x n c (prependBit A A.zero r):=by
  rintro ⟨j,_,⟨he,_⟩|⟨he,_⟩⟩
  · unfold tritAddr2949 at he
    have h:=prepend_graph A P A.zero r hr
    have h':=prepend_graph A P (A.succ j) A.zero (Or.inl rfl)
    rw [he] at h
    exact (C).noZero j (div_unique A C _ _ _ _ _ _ h h').1.symm
  · unfold tritAddr2949 at he
    have h:=prepend_graph A P A.zero r hr
    have h':=prepend_graph A P (A.succ j) (oneA A) (Or.inr rfl)
    rw [he] at h
    exact (C).noZero j (div_unique A C _ _ _ _ _ _ h h').1.symm

-- All physical trit bits except the true cell to be cleared remain
-- identical when the carry cursor advances. Covers blank origin/padding.
include P in
theorem unchangedTrit2957(x n c p r:A.α)(hp:p≠A.succ c)(hr:r=A.zero∨r=oneA A):
    tapeBitSpec2949 A P x n c (prependBit A p r)↔
    tapeBitSpec2949 A P x n (A.succ c) (prependBit A p r):=by
  rcases zero_or_succ A C p with rfl|⟨j,rfl⟩
  · exact Iff.intro (fun h=>False.elim (originBlank2957 A P x n c r hr h))
      (fun h=>False.elim (originBlank2957 A P x n (A.succ c) r hr h))
  · by_cases hj:ltP A j n
    · have hjc:j≠c:=fun h=>hp (congrArg A.succ h)
      have he:leP A c j↔leP A (A.succ c) j:=by
        constructor
        · intro h
          exact (succ_le_lt A C _ _).mpr (((le_lt_or_eq A C _ _).mp h).resolve_right (Ne.symm hjc))
        · exact fun h=>le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C c)) h
      rcases hr with rfl|rfl
      · change tapeBitSpec2949 A P x n c (tritAddr2949 A j A.zero)↔tapeBitSpec2949 A P x n (A.succ c) (tritAddr2949 A j A.zero)
        rw [tapeAtTrue2949 A P _ _ _ _ hj,tapeAtTrue2949 A P _ _ _ _ hj,he]
      · change tapeBitSpec2949 A P x n c (tritAddr2949 A j (oneA A))↔tapeBitSpec2949 A P x n (A.succ c) (tritAddr2949 A j (oneA A))
        rw [tapeAtFalse2949 A P _ _ _ _ hj,tapeAtFalse2949 A P _ _ _ _ hj,he]
    · have h:=not_lt_le A C _ _ hj
      change tapeBitSpec2949 A P x n c (tritAddr2949 A j r)↔_
      exact Iff.intro (fun h'=>False.elim (tapeAfterBlank2949 A P x n c j r h hr h'))
        (fun h'=>False.elim (tapeAfterBlank2949 A P x n (A.succ c) j r h hr h'))

-- Actual literal workUpdateI on tape 0 for the true-bit carry transition.
-- The only packing premise is that the exact two tape rows are
-- interleaved at their real dynamic cell addresses in the same W.
include P in
theorem carryTrueWork2957(q b n T row x c W:A.α)(hc:ltP A c n)
    (h0:linkedTape2957 A P q b n T row x c W)
    (h1:linkedTape2957 A P q b n T (sc M row) x (A.succ c) W):
    workUpdateI M q b n T row A.zero (A.succ c) (oneA A) W:=by
  intro p hp
  change leP A p T at hp
  obtain ⟨hlo,hhi⟩:=h0 p hp
  obtain ⟨hlo',hhi'⟩:=h1 p hp
  constructor
  · intro he
    subst p
    apply Or.inr
    apply Or.inl
    refine ⟨rfl,?_,?_⟩
    · intro h
      have ht:leP A (A.succ c) c∧(M).bit c x:=
        (tapeAtTrue2949 A P _ _ _ _ hc).mp (hlo'.mp h)
      exact lt_not_le A C _ _ (lt_self_succ A C c) ht.1
    · apply hhi'.mpr
      apply (tapeAtFalse2949 A P _ _ _ _ hc).mpr
      intro ht
      exact lt_not_le A C _ _ (lt_self_succ A C c) ht.1
  · intro hne
    exact ⟨hlo.trans ((unchangedTrit2957 A P x n c p A.zero hne (Or.inl rfl)).trans hlo'.symm),
      hhi.trans ((unchangedTrit2957 A P x n c p (oneA A) hne (Or.inr rfl)).trans hhi'.symm)⟩

#print axioms originBlank2957
#print axioms unchangedTrit2957
#print axioms carryTrueWork2957
end ATG.PAResearch.L2781
