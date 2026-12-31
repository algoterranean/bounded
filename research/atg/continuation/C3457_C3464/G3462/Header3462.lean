import RankModel3454
import DynamicStep2957
namespace G3462
open G3446 ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATG.PAResearch.NativeDynamic2957
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def headerSize (M:Model)(q b:M.Num):M.Num:=
  scM M (M.add (scM M q) (M.mul (M.mul q (num M 972)) (M.add b (num M 22))))

def Header (M:Model)(q b:M.Num)(E:M.Str):Prop:=
  M.le M.one q ∧ M.length E=headerSize M q b ∧
  (∀j,ltM M j q→M.bit j E) ∧ ¬M.bit q E

theorem fullCode_header (M:Model)(q b:M.Num)(E R:M.Str)
    (h:Eval M (rankEnvM M q b) (fun i=>if i=0 then E else R)
      (fullCodeFormula .decision)) : Header M q b E:=by
  unfold fullCodeFormula at h
  simp only [le,eq,len,free,PaperI.NativeFormula.and,bit,all,lt,imp,PaperI.NativeFormula.not,
    succ,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,numeral,evalNumeral,tapes,fields,scans,
    Eval,ATG.TwoSorted.evalTerm,ATG.TwoSorted.push,rankEnvM,if_pos,if_false,show (1:Nat)≠0 from by decide] at h
  exact ⟨h.1,h.2.1,fun j hj=>h.2.2.2.1 j hj.1 hj,h.2.2.2.2.1⟩

theorem static_header (M:Model)(q b:M.Num)(E R:M.Str)
    (h:Eval M (rankEnvM M q b) (fun i=>if i=0 then E else R)
      (staticFormula .decision)) : Header M q b E:=
  fullCode_header M q b E R h.2

/-- Only elementary ordered-semiring cancellation is needed for the
literal static header comparison. -/
structure HeaderArith (M:Model):Prop where
  add_left : ∀a b c,M.add a b=M.add a c→b=c
  add_right : ∀a b c,M.add a c=M.add b c→a=b
  mul_left : ∀a b c, a≠M.zero→M.mul a b=M.mul a c→b=c
  nonzero_count : ∀q,M.le M.one q→M.mul q (num M 972)≠M.zero

theorem header_q_unique (M:Model)(J:RankOrder M)(q b q' b':M.Num)(E:M.Str)
    (h:Header M q b E)(h':Header M q' b' E):q=q':=by
  rcases J.trich q q' with hlo|he|hhi
  · exact False.elim (h.2.2.2 (h'.2.2.1 q hlo))
  · exact he
  · exact False.elim (h'.2.2.2 (h.2.2.1 q' hhi))

theorem header_dims_unique (M:Model)(J:RankOrder M)(A:HeaderArith M)
    (q b q' b':M.Num)(E:M.Str)(h:Header M q b E)(h':Header M q' b' E):
    q=q' ∧ b=b':=by
  have hq:=header_q_unique M J q b q' b' E h h'
  subst q'
  have he:=h.2.1.symm.trans h'.2.1
  unfold headerSize scM at he
  have hh:=A.add_right _ _ _ he
  have hh':=A.add_left _ _ _ hh
  have hk:=A.mul_left _ _ _ (A.nonzero_count q h.1) hh'
  exact ⟨rfl,A.add_right _ _ _ hk⟩

theorem actual_static_dims_unique (M:Model)(J:RankOrder M)(A:HeaderArith M)
    (q b q' b':M.Num)(E R R':M.Str)
    (h:Eval M (rankEnvM M q b) (fun i=>if i=0 then E else R) (staticFormula .decision))
    (h':Eval M (rankEnvM M q' b') (fun i=>if i=0 then E else R') (staticFormula .decision)):
    q=q'∧b=b':=
  header_dims_unique M J A q b q' b' E (static_header M q b E R h) (static_header M q' b' E R' h')

#print axioms fullCode_header
#print axioms static_header
#print axioms header_q_unique
#print axioms header_dims_unique
#print axioms actual_static_dims_unique
end
end G3462
