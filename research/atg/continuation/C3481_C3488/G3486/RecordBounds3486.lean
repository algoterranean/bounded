import FullMagnitude3486
import Budget3454
import PaperIOrdinaryVerifier

namespace G3486
open G3446 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def sc (M:Model)(x:M.Num):M.Num:=M.add x M.one

structure PaidOrder (M:Model):Prop where
  order : OrderFacts M
  one_mul : ∀a,M.mul M.one a=a
  mul_one : ∀a,M.mul a M.one=a

theorem mul_cover_l {M:Model}(O:PaidOrder M)(a b:M.Num)(hb:M.le M.one b):
    M.le a (M.mul a b) := by
  simpa [O.mul_one] using O.order.mulMono a M.one a b (O.order.refl a) hb

theorem mul_cover_r {M:Model}(O:PaidOrder M)(a b:M.Num)(ha:M.le M.one a):
    M.le b (M.mul a b) := by
  simpa [O.one_mul] using O.order.mulMono M.one b a b ha (O.order.refl b)

theorem rank_fields_bound (M:Model)(O:PaidOrder M)(q b:M.Num)(R:M.Str)
    (h:Eval M (fun i=>if i=0 then q else b) (fun _=>R) rankFormula):
    M.le q (M.length R) ∧ M.le b (M.length R) := by
  have harea:M.le (M.mul (sc M (sc M q)) b) (M.length R):=h.1
  have hb:M.le M.one b:=h.2.1
  have hq2:M.le q (sc M (sc M q)):=O.order.trans _ _ _ (O.order.addL q M.one) (O.order.addL (sc M q) M.one)
  refine ⟨O.order.trans _ _ _ hq2 (O.order.trans _ _ _ (mul_cover_l O _ _ hb) harea),?_⟩
  exact O.order.trans _ _ _ (mul_cover_r O _ _ (O.order.addR (sc M q) M.one)) harea

theorem static_fields_bound (M:Model)(O:PaidOrder M)(q b:M.Num)(E R:M.Str)
    (h:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then E else R) (staticFormula .decision)):
    M.le q (M.length R)∧M.le b (M.length R):=by
  have hr:=h.1
  rw [renameSformula_eval] at hr
  exact rank_fields_bound M O q b R hr

theorem row_size_positive (M:Model)(O:PaidOrder M)(n:NEnv M)(s:SEnv M):
    M.le M.one (evalTerm M n s (dynRowSize .decision 0)) := by
  have h2:M.le M.one (evalTerm M n s (numeral 2 0)):=by
    change M.le M.one (M.add (M.add M.zero M.one) M.one)
    exact O.order.addR _ _
  have hq:M.le M.one (evalTerm M n s (add dynQ (numeral 2) 0)):=
    O.order.trans _ _ _ h2 (O.order.addR _ _)
  have hh:M.le M.one (evalTerm M n s (dynHeadBase 0)):=
    O.order.trans _ _ _ hq (O.order.addL _ _)
  have hc:M.le M.one (evalTerm M n s (dynCellBase .decision 0)):=
    O.order.trans _ _ _ hh (O.order.addL _ _)
  have ho:M.le M.one (evalTerm M n s (dynOutBase .decision 0)):=
    O.order.trans _ _ _ hc (O.order.addL _ _)
  exact O.order.trans _ _ _ ho (O.order.addL _ _)

theorem record_fields_bound (M:Model)(O:PaidOrder M)(q b n t:M.Num)(E F Z:M.Str)(v:Bool)
    (h:Eval M (terminalNums M q b n t) (terminalStrings M E F Z) (firstRecord v)):
    M.le q (M.length Z) ∧ M.le b (M.length Z) ∧ M.le n (M.length F) ∧ M.le t (M.length Z) := by
  have hstat:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then E else Z) (staticFormula .decision):=by
    apply (formula_local (staticFormula .decision) (staticFormula_scoped .decision)
      (n:=terminalNums M q b n t) (n':=fun i=>if i=0 then q else b)
      (s:=terminalStrings M E F Z) (s':=fun i=>if i=0 then E else Z) ?_ ?_).mp h.1.1
    · intro i hi;interval_cases i <;> rfl
    · intro i hi;interval_cases i <;> rfl
  have hbody:=h.1.2
  have hF:M.length F=sc M n:=hbody.1
  let ns:=terminalNums M q b n t
  let ss:=terminalStrings M E F Z
  let rows:=evalTerm M ns ss (dynRowSize .decision 0)
  let rank:=evalTerm M ns ss (dynRankSize 0)
  have hZ:M.length Z=sc M (M.add rank (M.mul (sc M t) rows)):=hbody.2.2.1
  have hrow:=row_size_positive M O ns ss
  obtain ⟨hq,hb⟩:=static_fields_bound M O q b E Z hstat
  refine ⟨hq,hb,?_,?_⟩
  · rw [hF];exact O.order.addL _ _
  · rw [hZ]
    exact O.order.trans _ _ _ (O.order.addL t M.one)
      (O.order.trans _ _ _ (mul_cover_l O _ _ hrow)
        (O.order.trans _ _ _ (O.order.addR _ _) (O.order.addL _ _)))

theorem clock_fields_bound (M:Model)(O:PaidOrder M)(n t d:M.Num)(W:M.Str)
    (h:Eval M (clockNums M n t d) (fun _=>W) clockFormula):
    M.le d (M.length W) ∧ M.le t (M.length W):=by
  have hW:M.length W=sc M (M.mul (sc M d) (sc M t)):=h.1
  rw [hW]
  exact ⟨O.order.trans _ _ _ (O.order.addL d M.one)
      (O.order.trans _ _ _ (mul_cover_l O _ _ (O.order.addR t M.one)) (O.order.addL _ _)),
    O.order.trans _ _ _ (O.order.addL t M.one)
      (O.order.trans _ _ _ (mul_cover_r O _ _ (O.order.addR d M.one)) (O.order.addL _ _))⟩

#print axioms mul_cover_l
#print axioms mul_cover_r
#print axioms rank_fields_bound
#print axioms static_fields_bound
#print axioms row_size_positive
#print axioms record_fields_bound
#print axioms clock_fields_bound
end G3486
