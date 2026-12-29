import Std
namespace D2282

def charSign (b : Bool) : Int := if b then -1 else 1

theorem pair_cancel (b : Bool) : charSign b + charSign (!b)=0 := by
  cases b <;> decide

-- Error budget for all nontrivial affine Fourier characters.
theorem bias_budget (m q s r : Nat) (hr:r≤s) (hq:m*2^s<q) :
    (2^r-1)*m<q := by
  have hpow : 2^r ≤ 2^s := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hr
  have hle : (2^r-1)*m ≤ 2^s*m :=
    Nat.mul_le_mul_right m (Nat.le_trans (Nat.sub_le _ _) hpow)
  rw [Nat.mul_comm (2^s) m] at hle
  exact Nat.lt_of_le_of_lt hle hq

-- Integer-scaled positivity after the Fourier error bound.
theorem positive_hit (total loss scale hits : Nat)
    (h:loss<total) (mass:total≤scale*hits+loss) : 0<hits := by
  by_cases hh : hits=0
  · simp [hh] at mass
    omega
  · omega

-- A local slice chosen through a true plan witness retains a
-- consistent plan. Its restricted affine rank bound is a separate
-- linear-space lemma, not assuming the actual plan is public.
theorem slice_plan_hit {W Y : Type} (fiber plan good : W→Prop) (proj : W→Y)
    (tape : List W)
    (sound : ∀ w,fiber w→plan w→good w)
    (hits : ∀ y, (∃ w,fiber w∧plan w∧proj w=y) →
      ∃ v∈tape,fiber v∧plan v∧proj v=y)
    (w : W) (hw : fiber w ∧ plan w) :
    ∃ v∈tape,good v ∧ proj v=proj w := by
  obtain ⟨v,hv,hf,hp,hy⟩ := hits (proj w) ⟨w,hw.1,hw.2,rfl⟩
  exact ⟨v,hv,sound v hf hp,hy⟩

-- With a genuine separate YES assignment Q is positive independently
-- of the submitted witness. A NO is safe only against invalid challenge.
theorem reply_pass {W : Type} (Val : W→Prop) (get : Option W)
    (sound : ∀ w,get=some w→Val w)
    (complete : (∃ w,Val w)→∃ w,get=some w)
    (challenge : W) :
    (∃ w,get=some w ∧ Val w) ∨ (get=none ∧ ¬Val challenge) := by
  cases h : get with
  | none =>
    right
    refine ⟨rfl,?_⟩
    intro hv
    obtain ⟨w,hh⟩ := complete ⟨challenge,hv⟩
    rw [h] at hh
    cases hh
  | some w =>
    exact Or.inl ⟨w,rfl,sound w h⟩

theorem genuine_no_failure {W : Type} (Val : W→Prop)
    (repair : Option W) (w : W) (h : repair=none ∧ Val w) :
    (∃ a,Val a) ∧ repair=none := ⟨⟨w,h.2⟩,h.1⟩

theorem first_owner_repeat {F Z : Type} (record : F→Z)
    (a b : F) (h : a=b) : record a=record b := congrArg record h

#print axioms pair_cancel
#print axioms bias_budget
#print axioms positive_hit
#print axioms slice_plan_hit
#print axioms reply_pass
#print axioms genuine_no_failure
#print axioms first_owner_repeat
end D2282
