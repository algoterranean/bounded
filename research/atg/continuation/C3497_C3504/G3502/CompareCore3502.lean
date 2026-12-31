import ClockPrefix3502
namespace G3502
open G3494 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixInternal
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 3000000

variable {M:Model}(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include HV ss

theorem capped_order (t x y u v:M.Num)(hx:M.le x y)
    (hu:(M.le x t∧u=x)∨(M.le t x∧u=t))
    (hv:(M.le y t∧v=y)∨(M.le t y∧v=t)):M.le u v:=by
  let F:=basic_facts M HV ss
  rcases hu with ⟨ha,rfl⟩|⟨ha,rfl⟩ <;> rcases hv with ⟨hb,rfl⟩|⟨hb,rfl⟩
  · exact hx
  · exact ha
  · exact le_trans F HV ss _ _ _ ha hx
  · exact le_refl F _

theorem recurrence_order (b c t u v x y:M.Num)(hbc:M.le b c)(huv:M.le u v)
    (hx:Recurrence M b t u x)(hy:Recurrence M c t v y): M.le x y:=by
  let F:=basic_facts M HV ss
  apply capped_order HV ss t (M.mul b u) (M.mul c v) x y _ hx hy
  exact le_trans F HV ss _ _ _ (mul_mono F HV ss b c u hbc) (mul_mono_left F HV ss u v c huv)

theorem saturated (b t:M.Num)(hb:M.le M.one b):M.le t (M.mul b t):=by
  let F:=basic_facts M HV ss
  have h:=mul_mono_left F HV ss M.one b t hb
  simpa [mul_oneI F HV ss t,mul_comm F HV ss t b] using h

theorem recurrence_square (b t u v w:M.Num)(hb:M.le M.one b)
    (h1:Recurrence M b t u v)(h2:Recurrence M b t v w):
    Recurrence M (M.mul b b) t u w:=by
  let F:=basic_facts M HV ss
  rcases h1 with ⟨h,he1⟩|⟨h,he1⟩
  · subst v
    unfold Recurrence at h2 ⊢
    rw [mul_assoc F HV ss];exact h2
  · subst v
    have hsat:=saturated HV ss b t hb
    have hwt:w=t:=by
      rcases h2 with ⟨hle,he⟩|⟨_,he⟩
      · exact he.trans (F.B7 _ _ hle hsat)
      · exact he
    refine Or.inr ⟨?_,hwt⟩
    rw [mul_assoc F HV ss]
    exact le_trans F HV ss _ _ _ hsat (mul_mono_left F HV ss t (M.mul b u) b h)

omit HV ss in
def double (M:Model)(i:M.Num):M.Num:=M.add i i

theorem double_mono (i j:M.Num)(h:M.le i j):M.le (double M i) (double M j):=by
  let F:=basic_facts M HV ss
  exact le_trans F HV ss _ _ _ (add_le_add_right F HV ss _ _ _ h) (add_le_add_left F HV ss _ _ _ h)

theorem double_suc (i:M.Num):double M (suc M i)=suc M (suc M (double M i)):=by
  let F:=basic_facts M HV ss
  unfold double
  rw [F.B4,suc_add F HV ss]

theorem double_zero :double M M.zero=M.zero:=(basic_facts M HV ss).B3 _

#print axioms capped_order
#print axioms recurrence_order
#print axioms saturated
#print axioms recurrence_square
#print axioms double_mono
#print axioms double_suc
#print axioms double_zero
end G3502
