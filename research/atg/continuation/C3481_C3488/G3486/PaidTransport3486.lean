import RecordBounds3486

namespace G3486
open G3446 ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar
open PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.PrefixVerifier
open ATGPaperIIIV0Arith
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {P:Structure}{H:SmallFacts P}
abbrev Big (P:Structure) := fullMagnitude P
abbrev SmallModel (P:Structure)(H:SmallFacts P):=lenModel P H

include H in
theorem paid_by_length (a:(Big P).Num)(W:(Big P).Str)(ha:(Big P).le a ((Big P).length W)):
    small P a:=H.down a _ ha ⟨W,rfl⟩

theorem extend_pair (a b:(SmallModel P H).Num):
    extendNum (fun i=>if i=0 then a else b)=
      (fun i=>if i=0 then a.val else b.val) := by
  funext i
  by_cases h:i=0 <;> simp [extendNum,h]

theorem extend_terminal (q b n t:(SmallModel P H).Num):
    extendNum (terminalNums (SmallModel P H) q b n t)=
      terminalNums (Big P) q.val b.val n.val t.val := by
  funext i
  unfold extendNum terminalNums
  by_cases h:i=0 <;> try simp [h]
  by_cases h1:i=1 <;> try simp [h,h1]
  by_cases h2:i=2 <;> simp [h,h1,h2]

theorem extend_clock (n t d:(SmallModel P H).Num):
    extendNum (clockNums (SmallModel P H) n t d)=
      clockNums (Big P) n.val t.val d.val := by
  funext i
  unfold extendNum clockNums
  by_cases h:i=0
  · subst i;rfl
  by_cases h1:i=1 <;> simp [h,h1]

theorem static_absolute (q b:(SmallModel P H).Num)(E R:P.Carrier):
    Eval (Big P) (fun i=>if i=0 then q.val else b.val) (fun i=>if i=0 then E else R) (staticFormula .decision) ↔
    Eval (SmallModel P H) (fun i=>if i=0 then q else b) (fun i=>if i=0 then E else R) (staticFormula .decision):=by
  rw [←extend_pair q b]
  exact bounded_magnitude_absolute _ _ _

theorem record_absolute (q b n t:(SmallModel P H).Num)(E F Z:P.Carrier)(v:Bool):
    Eval (Big P) (terminalNums (Big P) q.val b.val n.val t.val)
      (terminalStrings (Big P) E F Z) (firstRecord v) ↔
    Eval (SmallModel P H) (terminalNums (SmallModel P H) q b n t)
      (terminalStrings (SmallModel P H) E F Z) (firstRecord v):=by
  rw [←extend_terminal q b n t]
  exact bounded_magnitude_absolute _ _ _

theorem clock_absolute (n t d:(SmallModel P H).Num)(W:P.Carrier):
    Eval (Big P) (clockNums (Big P) n.val t.val d.val) (fun _=>W) clockFormula↔
    Eval (SmallModel P H) (clockNums (SmallModel P H) n t d) (fun _=>W) clockFormula:=by
  rw [←extend_clock n t d]
  exact bounded_magnitude_absolute _ _ _

theorem big_marked_iff (O:PaidOrder (Big P))(F:P.Carrier):
    MarkedI (Big P) F↔MarkedI (SmallModel P H) F:=by
  constructor
  · rintro ⟨n,hn,hb⟩
    have hle:(Big P).le n ((Big P).length F):=hn.symm ▸ O.order.addL n (Big P).one
    let u:(SmallModel P H).Num:=⟨n,paid_by_length (H:=H) n F hle⟩
    exact ⟨u,Subtype.ext hn,hb⟩
  · rintro ⟨n,hn,hb⟩
    exact ⟨n.val,congrArg Subtype.val hn,hb⟩

theorem ordinary_sat_absolute (F:P.Carrier):
    OrdinarySatI (Big P) F↔OrdinarySatI (SmallModel P H) F:=by
  unfold OrdinarySatI
  apply exists_congr
  intro A
  exact bounded_magnitude_absolute _ (fun _=>(SmallModel P H).zero) (rawInputs (SmallModel P H) F A)

theorem valid_code_absolute (O:PaidOrder (Big P))(E:P.Carrier):
    ValidDecCodeI (Big P) E↔ValidDecCodeI (SmallModel P H) E:=by
  constructor
  · rintro ⟨q,b,R,h⟩
    obtain ⟨hq,hb⟩:=static_fields_bound (Big P) O q b E R h
    let q' : (SmallModel P H).Num:=⟨q,paid_by_length (H:=H) q R hq⟩
    let b' : (SmallModel P H).Num:=⟨b,paid_by_length (H:=H) b R hb⟩
    exact ⟨q',b',R,(static_absolute q' b' E R).mp h⟩
  · rintro ⟨q,b,R,h⟩
    exact ⟨q.val,b.val,R,(static_absolute q b E R).mpr h⟩

theorem clocked_terminal_absolute (O:PaidOrder (Big P))(E F:P.Carrier)
    (d:(SmallModel P H).Num)(v:Bool):
    ClockedTerminalI (Big P) v E F d.val ↔ ClockedTerminalI (SmallModel P H) v E F d:=by
  constructor
  · rintro ⟨t,q,b,n,Z,W,h,hc⟩
    obtain ⟨hq,hb,hn,ht⟩:=record_fields_bound (Big P) O q b n t E F Z v h
    let q' : (SmallModel P H).Num:=⟨q,paid_by_length (H:=H) q Z hq⟩
    let b' : (SmallModel P H).Num:=⟨b,paid_by_length (H:=H) b Z hb⟩
    let n' : (SmallModel P H).Num:=⟨n,paid_by_length (H:=H) n F hn⟩
    let t' : (SmallModel P H).Num:=⟨t,paid_by_length (H:=H) t Z ht⟩
    exact ⟨t',q',b',n',Z,W,(record_absolute q' b' n' t' E F Z v).mp h,
      (clock_absolute n' t' d W).mp hc⟩
  · rintro ⟨t,q,b,n,Z,W,h,hc⟩
    exact ⟨t.val,q.val,b.val,n.val,Z,W,(record_absolute q b n t E F Z v).mpr h,
      (clock_absolute n t d W).mpr hc⟩

-- Any genuine actual physical clock already pays its internal degree.
include H in
theorem degree_paid_by_actual_clock (O:PaidOrder (Big P))(v:Bool)(E F:P.Carrier)(d:P.Carrier)
    (h:ClockedTerminalI (Big P) v E F d):small P d:=by
  obtain ⟨t,q,b,n,Z,W,_,hc⟩:=h
  obtain ⟨hd,_⟩:=clock_fields_bound (Big P) O n t d W hc
  exact paid_by_length (H:=H) d W hd

#print axioms paid_by_length
#print axioms extend_pair
#print axioms extend_terminal
#print axioms extend_clock
#print axioms static_absolute
#print axioms record_absolute
#print axioms clock_absolute
#print axioms big_marked_iff
#print axioms ordinary_sat_absolute
#print axioms valid_code_absolute
#print axioms clocked_terminal_absolute
#print axioms degree_paid_by_actual_clock
end
end G3486
