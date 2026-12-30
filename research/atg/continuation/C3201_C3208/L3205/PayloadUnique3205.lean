import Payload3205
namespace ATG.PAResearch.L3205
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "I" => expanded_induction A C0
local notation "M" => actual_PA_words A P

theorem bit_zero_rem (x:A.α):(M).bit A.zero x↔(E).rem x (twoA A)=oneA A:=by
  change BitRel E Q x A.zero↔_
  unfold BitRel
  constructor
  · rintro ⟨y,hy,hr⟩
    rwa [(div_at_zero A P _ _).mp hy] at hr
  · intro hr
    exact ⟨x,(div_at_zero A P _ _).mpr rfl,hr⟩

theorem bit_next_half (x i:A.α):(M).bit (A.succ i) x↔(M).bit i ((Q).half x):=by
  change BitRel E Q x (A.succ i)↔BitRel E Q ((Q).half x) i
  unfold BitRel
  simp only [half_shift A P]

theorem rem_zero_one (x:A.α):(E).rem x (twoA A)=A.zero∨(E).rem x (twoA A)=oneA A:=by
  have hr:ltP A ((E).rem x (twoA A)) (A.succ (A.succ A.zero)):=
    (intended_div_graph A C0 x (twoA A) (succ_pos A C0 _)).2
  rcases (lt_succ_cases A C0 _ _).mp hr with hr|hr
  · rcases (lt_succ_cases A C0 _ _).mp hr with hr|hr
    · exact False.elim (not_lt_zero A C0 _ hr)
    · exact Or.inl hr
  · exact Or.inr hr

theorem rem_agree (x y:A.α)(h:(M).bit A.zero x↔(M).bit A.zero y):
    (E).rem x (twoA A)=(E).rem y (twoA A):=by
  rw [bit_zero_rem A P,bit_zero_rem A P] at h
  rcases rem_zero_one A P x with hx|hx <;> rcases rem_zero_one A P y with hy|hy
  · exact hx.trans hy.symm
  · exact False.elim ((C0).noZero A.zero ((h.mpr hy).symm.trans hx))
  · exact False.elim ((C0).noZero A.zero ((h.mp hx).symm.trans hy))
  · exact hx.trans hy.symm

-- Free k, universally bound x,y. Explicit literal induction invariant:
-- if two k-bit numeric payloads agree on every bit then they are equal.
def uniquePayloadD : DFormula :=
  .all (.all (.imp
    (dand (dand (divAt (.var 1) (.var 2) .zero)
                (divAt (.var 0) (.var 2) .zero))
          (dallBelow (.var 2)
            (payloadIffD (bitD (.var 2) (.var 0)) (bitD (.var 1) (.var 0)))))
    (.eq (.var 1) (.var 0))))

theorem uniquePayload_eval (k:A.α)(ρ:A.Env):
    feval E (push k ρ) uniquePayloadD↔
      ∀x y,divRel E Q x k A.zero→divRel E Q y k A.zero→
        (∀i,ltP A i k→((M).bit i x↔(M).bit i y))→x=y:=by
  unfold uniquePayloadD
  change (∀x y,feval E (push y (push x (push k ρ))) (dand _ _)→_)↔_
  simp only [Arithmetic.dand_eval,divAt_eval A P,Arithmetic.dallBelow_eval E H]
  have hh(x y i:A.α):feval E (push i (push y (push x (push k ρ))))
      (payloadIffD (bitD (.var 2) (.var 0)) (bitD (.var 1) (.var 0))) ↔
      ((M).bit i x↔(M).bit i y):=by
    unfold payloadIffD
    rw [Arithmetic.dand_eval]
    change ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧
      (feval E _ (bitD _ _)→feval E _ (bitD _ _)))↔_
    rw [bitD_internal E H Q,bitD_internal E H Q]
    exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  simp only [hh]
  constructor
  · intro h x y hx hy hb;exact h x y ⟨⟨hx,hy⟩,hb⟩
  · intro h x y hh;exact h x y hh.1.1 hh.1.2 hh.2

theorem actual_payload_unique (x y k:A.α)(hx:divRel E Q x k A.zero)
    (hy:divRel E Q y k A.zero)(hb:∀i,ltP A i k→((M).bit i x↔(M).bit i y)):x=y:=by
  let ρ:A.Env:=fun _=>A.zero
  have h0:feval E (push A.zero ρ) uniquePayloadD :=
    (uniquePayload_eval A P _ _).mpr (fun x y hx hy _=>
      ((div_at_zero A P _ _).mp hx).symm.trans ((div_at_zero A P _ _).mp hy))
  have hs(k:A.α)(hk:feval E (push k ρ) uniquePayloadD):
    feval E (push (A.succ k) ρ) uniquePayloadD:=by
    apply (uniquePayload_eval A P _ _).mpr
    intro x y hx hy hbits
    have he:= (uniquePayload_eval A P _ _).mp hk ((Q).half x) ((Q).half y)
      ((half_shift A P _ _ _).mp hx) ((half_shift A P _ _ _).mp hy)
      (fun i hi=>by
        rw [←bit_next_half A P,←bit_next_half A P]
        apply hbits
        obtain ⟨d,hd⟩:=hi
        exact ⟨d,by rw [succ_add A C0,hd]⟩)
    have hr:=rem_agree A P x y (hbits _ (succ_pos A C0 k))
    have hX: x=A.add (A.mul (twoA A) ((Q).half x)) ((E).rem x (twoA A)):=
      (intended_div_graph A C0 x (twoA A) (succ_pos A C0 _)).1
    have hY: y=A.add (A.mul (twoA A) ((Q).half y)) ((E).rem y (twoA A)):=
      (intended_div_graph A C0 y (twoA A) (succ_pos A C0 _)).1
    rw [he,hr] at hX
    exact hX.trans hY.symm
  exact (uniquePayload_eval A P _ _).mp (I uniquePayloadD ρ h0 hs k) x y hx hy hb

-- Minimal little-endian field has either k=0 and zero value, or a
-- one at its highest payload bit. This implies the actual numerical length.
theorem payload_minimal_length (x k:A.α)(hx:divRel E Q x k A.zero)
    (hm:k=A.zero∨∃j,k=A.succ j∧(M).bit j x):
    (M).length x=k:=by
  rcases hm with rfl|⟨j,rfl,hbit⟩
  · have hz:=((div_at_zero A P _ _).mp hx).symm
    subst x
    exact ((actualWordGraphs E H (expanded_beta A C0) I Q (expanded_length_laws A C0)).len_exact _ _ |>.mp
      (Or.inl ⟨rfl,rfl⟩)).symm
  · change BitRel E Q x j at hbit
    obtain ⟨u,hu,hr⟩:=hbit
    obtain ⟨v,hv,hq⟩:=(div_at_succ A P _ _ _).mp hx
    have he:=div_internal_unique E H I Q _ _ _ _ hu hv
    rw [←he] at hq
    have huval:u=oneA A:=by
      have hdec:u=A.add (A.mul (twoA A) ((Q).half u)) ((E).rem u (twoA A)):=
        (intended_div_graph A C0 u (twoA A) (succ_pos A C0 _)).1
      rw [←hq,(C0).mul0,zero_add A C0] at hdec
      exact hdec.trans hr
    rw [huval] at hu
    exact ((actualWordGraphs E H (expanded_beta A C0) I Q (expanded_length_laws A C0)).len_exact _ _ |>.mp
      (Or.inr ⟨j,rfl,hu⟩)).symm

#print axioms uniquePayload_eval
#print axioms actual_payload_unique
#print axioms payload_minimal_length
end ATG.PAResearch.L3205
