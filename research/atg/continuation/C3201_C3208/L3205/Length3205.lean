import Native2653
namespace ATG.PAResearch.L3205
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549
open Arithmetic (feval beta push)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C
local notation "B" => expanded_beta A C
local notation "L" => expanded_length_laws A C
local notation "M" => actual_PA_words A P

-- Zero is absorbing even if the actual internal sequence starts at x.
include P in
theorem zeroAfter3205(z n start a b:A.α)(h:divLocal E Q z n a b)
    (hstart:beta E a b start=A.zero):
    ∀i,leP A i n→leP A start i→beta E a b i=A.zero:=by
  let ρ:A.Env:=fun
    | 0=>n | 1=>start | 2=>a | 3=>b | _=>A.zero
  let f:DFormula:=.imp (dle (.var 0) (.var 1)) (.imp (dle (.var 2) (.var 0)) (dbeta (.var 3) (.var 4) (.var 0) .zero))
  have exactF(i:A.α):feval E (push i ρ) f↔
      (leP A i n→leP A start i→beta E a b i=A.zero):=by
    unfold f
    change (feval E _ (dle _ _)→feval E _ (dle _ _)→feval E _ (dbeta _ _ _ _))↔_
    rw [Arithmetic.dle_eval E H,Arithmetic.dle_eval E H,Arithmetic.dbeta_eval E H]
    exact ⟨fun h hi hj=>(h hi hj).symm,fun h hi hj=>(h hi hj).symm⟩
  have hb:feval E (push A.zero ρ) f:=(exactF A.zero).mpr (fun _ h=>by
    have he:start=A.zero:=((le_lt_or_eq A C _ _).mp h).resolve_left (not_lt_zero A C _)
    exact he ▸ hstart)
  have step(i:A.α)(hi:feval E (push i ρ) f):feval E (push (A.succ i) ρ) f:=by
    apply (exactF _).mpr
    intro hn hsi
    rcases (le_lt_or_eq A C _ _).mp hsi with hlt|he
    · have hin:ltP A i n:=(succ_le_lt A C _ _).mp hn
      have hstarti:leP A start i:=(lt_succ_le A C _ _).mp hlt
      change beta E a b ((E).succ i)=A.zero
      rw [h.2 _ hin,(exactF _).mp hi (lt_le A _ _ hin) hstarti]
      exact (L).halfZero
    · exact he ▸ hstart
  intro i hi hj
  exact (exactF i).mp (I f ρ hb step i) hi hj

include P in
theorem divZeroLength3205(x k:A.α)(hx:divRel E Q x k A.zero):leP A ((M).length x) k:=by
  by_cases h:x=A.zero
  · subst x
    have hlen:(M).length A.zero=A.zero:=((actualWordGraphs E H B I Q L).len_exact _ _ |>.mp (Or.inl ⟨rfl,rfl⟩)).symm
    rw [hlen];exact zero_le A C _
  · obtain ⟨j,hj⟩:=highest_internal_exists E H B I Q L x h
    have hlen:A.succ j=(M).length x:=(actualWordGraphs E H B I Q L).len_exact _ _ |>.mp (Or.inr ⟨j,rfl,hj⟩)
    rw [←hlen]
    apply (succ_le_lt A C _ _).mpr
    by_contra hn
    have hkj:leP A k j:=not_lt_le A C _ _ hn
    obtain ⟨a,b,ha,hend⟩:=hx
    obtain ⟨c,d,hc,hend'⟩:=hj
    have hsame:=histories_unique E H I k a b c d (fun _ q=>(Q).half q)
      (ha.1.trans hc.1.symm) ha.2 (fun i hi=>hc.2 i (lt_le_trans A C _ _ _ hi hkj)) k (le_refl A C _)
    have hz:beta E c d k=A.zero:=hsame.symm.trans hend.symm
    have hz':=zeroAfter3205 A P x j k c d hc hz j (le_refl A C _) hkj
    exact (C).noZero A.zero (hend'.trans hz')
#print axioms zeroAfter3205
#print axioms divZeroLength3205
end ATG.PAResearch.L3205
