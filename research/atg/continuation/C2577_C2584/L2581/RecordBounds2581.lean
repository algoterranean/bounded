import PANative2525
namespace ATG.PAResearch.L2581
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.RankFormula PaperI.NativeFormula PaperI.Native
open ATGPaperIIIV0Arith
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Standard numeral interpreted by the actual PA operations.
noncomputable def num (k:Nat):A.α := nv M k

theorem num_succ (k:Nat):num A P (k+1)=A.succ (num A P k) := by
  change A.add (num A P k) (oneA A)=_
  exact add_one A C0 _

theorem num_two : num A P 2=twoA A := by
  rw [num_succ,num_succ]
  rfl

theorem num_positive (k:Nat) (hk:0<k):leP A (oneA A) (num A P k) := by
  cases k with
  | zero=>omega
  | succ k=>rw [num_succ];exact (succ_le_lt A C0 _ _).mpr (succ_pos A C0 _)

include P in
theorem add_mono₂ (a b c d:A.α) (h:leP A a b) (h':leP A c d):
    leP A (A.add a c) (A.add b d) := by
  have h1:=add_mono_left A C0 _ _ c h
  rw [add_comm A C0 c a,add_comm A C0 c b] at h1
  exact le_trans A C0 _ _ _ h1 (add_mono_left A C0 _ _ b h')

include P in
theorem mul_mono₂ (a b c d:A.α) (h:leP A a b) (h':leP A c d):
    leP A (A.mul a c) (A.mul b d) := by
  have h1:=mul_mono_left A C0 _ _ c h
  rw [mul_comm A C0 c a,mul_comm A C0 c b] at h1
  exact le_trans A C0 _ _ _ h1 (mul_mono_left A C0 _ _ b h')

include P in
theorem succ_mono (a b:A.α) (h:leP A a b):leP A (A.succ a) (A.succ b):=
  (succ_le_lt A C0 _ _).mpr ((lt_succ_le A C0 _ _).mpr h)

-- Explicit numerical sizes of the actual native decision format.
noncomputable def codeSize (q b:A.α):A.α :=
  A.succ (A.add (A.succ q) (A.mul (A.mul q (num A P (scans .decision)))
    (A.add b (num A P (2*fields .decision)))))

noncomputable def traceRowSize (q n t:A.α):A.α :=
  A.add (A.add (A.add (A.add q (num A P 2)) (A.add n (num A P 2)))
    (A.mul (num A P (tapes .decision)) (A.succ t))) (A.mul (num A P (2*tapes .decision)) (A.succ t))

noncomputable def traceSize (q b n t:A.α):A.α :=
  A.succ (A.add (A.mul (A.add q (num A P 2)) b) (A.mul (A.succ t) (traceRowSize A P q n t)))

theorem actual_static_dimensions (q b e Z:A.α)
    (h:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else Z) (staticFormula .decision)):
    leP A (oneA A) q ∧ (M).length e=codeSize A P q b := by
  have hq:leP A (oneA A) q:=h.2.1
  have hlen:=h.2.2.1
  refine ⟨hq,?_⟩
  -- Literal fullCodeFormula includes exact marked unary header + row stride.
  change (M).length e=A.add (A.add (A.add q (oneA A))
    (A.mul (A.mul q (num A P (scans .decision))) (A.add b (num A P (2*fields .decision))))) (oneA A) at hlen
  unfold codeSize
  rwa [add_one A C0,add_one A C0] at hlen

theorem actual_code_parameter_bounds (q b e Z:A.α)
    (h:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else Z) (staticFormula .decision)):
    leP A q ((M).length e)∧leP A b ((M).length e) := by
  obtain ⟨hq,hlen⟩:=actual_static_dimensions A P _ _ _ _ h
  rw [hlen]
  let c:=A.mul q (num A P (scans .decision))
  let stride:=A.add b (num A P (2*fields .decision))
  let area:=A.add (A.succ q) (A.mul c stride)
  have hlast:leP A area (A.succ area):=lt_le A _ _ (lt_self_succ A C0 _)
  have hq0:leP A q (A.succ q):=lt_le A _ _ (lt_self_succ A C0 _)
  refine ⟨le_trans A C0 _ _ _ hq0 (le_trans A C0 _ _ _ (add_ge_left A _ _) hlast),?_⟩
  have hc:leP A (oneA A) c:=by
    have hm:=mul_mono₂ A P _ _ _ _ hq (num_positive A P _ (by decide : 0<scans .decision))
    change leP A (A.mul (oneA A) (oneA A)) c at hm
    rw [one_mul A C0] at hm
    exact hm
  have hs:leP A b stride:=add_ge_left A _ _
  have hmul:leP A stride (A.mul c stride):=by
    have h:=mul_mono₂ A P _ _ _ _ hc (ATG.PAResearch.L2525.le_refl A C0 stride)
    rw [one_mul A C0] at h;exact h
  exact le_trans A C0 _ _ _ hs (le_trans A C0 _ _ _ hmul (le_trans A C0 _ _ _ (add_ge_right A C0 _ _) hlast))

theorem actual_terminal_dimensions (v:Bool) (q b n t e Z z:A.α)
    (h:Eval M (terminalNums M q b n t) (terminalStrings M e z Z) (PaperI.TerminalFormula.firstRecord v)):
    leP A q ((M).length e)∧leP A b ((M).length e)∧
      (M).length z=A.succ n∧(M).length Z=traceSize A P q b n t := by
  have hstatic:Eval M (fun i=>if i=0 then q else b)
      (fun i=>if i=0 then e else Z) (staticFormula .decision) := by
    -- staticFormula has no free numeric variables beyond 0,1.
    apply (formula_local (staticFormula .decision) (staticFormula_scoped .decision)
      (n:=terminalNums M q b n t) (n':=fun i=>if i=0 then q else b)
      (s:=terminalStrings M e z Z) (s':=fun i=>if i=0 then e else Z) ?_ ?_).mp h.1.1
    · intro i hi;rcases i with _|_|i <;> first | rfl | omega
    · intro i hi;rcases i with _|_|i <;> first | rfl | omega
  obtain ⟨hq,hb⟩:=actual_code_parameter_bounds A P _ _ _ _ hstatic
  have hin: (M).length z=A.add n (oneA A):=h.1.2.1
  have htrace:=h.1.2.2.2.1
  refine ⟨hq,hb,by rwa [add_one A C0] at hin,?_⟩
  change (M).length Z=A.add (A.add (A.mul (A.add q (num A P 2)) b)
      (A.mul (A.add t (oneA A)) (A.add
        (A.add (A.add (A.add (A.add q (num A P 2)) (A.add n (num A P 2)))
          (A.mul (num A P (tapes .decision)) (A.add t (oneA A))))
          (A.mul (num A P (2*tapes .decision)) (A.add t (oneA A))))
        A.zero))) (oneA A) at htrace
  unfold traceSize traceRowSize
  rwa [(C0).add0,add_one A C0,add_one A C0] at htrace

theorem traceSize_mono (q Q b B n N t T:A.α)
    (hq:leP A q Q)(hb:leP A b B)(hn:leP A n N)(ht:leP A t T):
    leP A (traceSize A P q b n t) (traceSize A P Q B N T) := by
  unfold traceSize traceRowSize
  apply succ_mono A P
  apply add_mono₂ A P
  · apply mul_mono₂ A P
    · exact add_mono₂ A P _ _ _ _ hq (ATG.PAResearch.L2525.le_refl A C0 _)
    · exact hb
  · apply mul_mono₂ A P
    · exact succ_mono A P _ _ ht
    · apply add_mono₂ A P
      · apply add_mono₂ A P
        · exact add_mono₂ A P _ _ _ _
            (add_mono₂ A P _ _ _ _ hq (ATG.PAResearch.L2525.le_refl A C0 _))
            (add_mono₂ A P _ _ _ _ hn (ATG.PAResearch.L2525.le_refl A C0 _))
        · exact mul_mono₂ A P _ _ _ _ (ATG.PAResearch.L2525.le_refl A C0 _) (succ_mono A P _ _ ht)
      · exact mul_mono₂ A P _ _ _ _ (ATG.PAResearch.L2525.le_refl A C0 _) (succ_mono A P _ _ ht)

#print axioms actual_code_parameter_bounds
#print axioms actual_terminal_dimensions
#print axioms traceSize_mono
end ATG.PAResearch.L2581
