import ReverseBuilder2990
namespace A2990
open A2966 A2982 PNP.TM PaperI.Native
open ATG.PaperII (Word)
open ATG.PaperII
set_option maxHeartbeats 800000
open ATG.PaperII.Loader ATG.PaperII.ConventionalNativeController
open ATG.PaperII.CanonicalRecords ATG.PaperII.StandardNativeDecision

theorem raw_accepted_fields (E F u challenge z:Word)
    (h:checkWordQ E F u challenge z=true):
    ∃ n,∃ M:TM n,∃ raw c,parse E=some ⟨n,M⟩∧unmark F=some raw∧parseCert z=some c∧
      u=degreeWord c.degree ∧ checkOrdinaryQ (serialize M) (mark raw) (degreeWord c.degree) challenge c=true:=by
  cases hz:parseCert z with
  | none=>rw [checkWordQ,hz] at h;contradiction
  | some c=>
    rw [checkWordQ,hz] at h
    cases he:parse E with
    | none=>unfold checkOrdinaryQ at h;rw [he] at h;cases hh:unmark F <;> simp [hh] at h
    | some m=>
      obtain ⟨n,M⟩:=m
      cases hf:unmark F with
      | none=>unfold checkOrdinaryQ at h;rw [he,hf] at h;contradiction
      | some raw=>
        have hh:=h
        unfold checkOrdinaryQ at hh
        rw [he,hf] at hh
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
        have hu:=hh.1.1.1.2.2
        have hmark:=unmark_exact hf
        refine ⟨n,M,raw,c,rfl,rfl,rfl,hu,?_⟩
        unfold checkOrdinaryQ
        rw [serialize_parse,unmark_mark]
        unfold checkOrdinaryQ at h
        rw [he,hf,hmark,hu] at h
        exact h

#print axioms raw_accepted_fields
end A2990
