import DiagonalActual2805
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2709 ATG.PAResearch.L2693 ATG.PAResearch.L2589
open ATG.PAResearch.L2669 ATG.PAResearch.L2717
set_option maxHeartbeats 4000000

-- Explicit free de Bruijn variable bound, not semantic closure only.
def TBound2805 (d:Nat):PATerm→Prop
  | .var i=>i<d
  | .zero=>True
  | .succ t=>TBound2805 d t
  | .add s t | .mul s t=>TBound2805 d s ∧ TBound2805 d t

def FBound2805 (d:Nat):DFormula→Prop
  | .eq s t=>TBound2805 d s ∧ TBound2805 d t
  | .neg f=>FBound2805 d f
  | .imp f g=>FBound2805 d f ∧ FBound2805 d g
  | .all f | .ex f=>FBound2805 (d+1) f

theorem lift_bound2805 {d:Nat}{t:PATerm}(ht:TBound2805 d t):TBound2805 (d+1) (liftT t):=by
  induction t with
  | var i=>exact Nat.succ_lt_succ ht
  | zero=>trivial
  | succ t ih=>exact ih ht
  | add s t ih jh | mul s t ih jh=>exact ⟨ih ht.1,jh ht.2⟩

theorem numeral_bound2805 (d n:Nat):TBound2805 d (PATerm.numeral n):=by
  induction n with
  | zero=>trivial
  | succ n ih=>exact ih

theorem under_bound2805 {a b:Nat}{s:TS}(hs:∀i,i<a→TBound2805 b (s i)):
    ∀i,i<a+1→TBound2805 (b+1) (under s i):=by
  intro i hi
  cases i with
  | zero=>exact Nat.zero_lt_succ _
  | succ i=>exact lift_bound2805 (hs i (Nat.lt_of_succ_lt_succ hi))

theorem substT_bound2805 {a b:Nat}{s:TS}(hs:∀i,i<a→TBound2805 b (s i))
    {t:PATerm}(ht:TBound2805 a t):TBound2805 b (substT s t):=by
  induction t with
  | var i=>exact hs i ht
  | zero=>trivial
  | succ t ih=>exact ih ht
  | add s t ih jh | mul s t ih jh=>exact ⟨ih ht.1,jh ht.2⟩

theorem substF_bound2805 {a b:Nat}{s:TS}(hs:∀i,i<a→TBound2805 b (s i))
    {f:DFormula}(hf:FBound2805 a f):FBound2805 b (substF s f):=by
  induction f generalizing a b s with
  | eq x y=>exact ⟨substT_bound2805 hs hf.1,substT_bound2805 hs hf.2⟩
  | neg f ih=>exact ih hs hf
  | imp f g ih jh=>exact ⟨ih hs hf.1,jh hs hf.2⟩
  | all f ih | ex f ih=>exact ih (under_bound2805 hs) hf

theorem substT_allbound2805 {b:Nat}{s:TS}(hs:∀i,TBound2805 b (s i))
    (t:PATerm):TBound2805 b (substT s t):=by
  induction t with
  | var i=>exact hs i
  | zero=>trivial
  | succ t ih=>exact ih
  | add s t ih jh | mul s t ih jh=>exact ⟨ih,jh⟩

theorem under_allbound2805 {b:Nat}{s:TS}(hs:∀i,TBound2805 b (s i)):
    ∀i,TBound2805 (b+1) (under s i):=by
  intro i
  cases i with
  | zero=>exact Nat.zero_lt_succ _
  | succ i=>exact lift_bound2805 (hs i)

theorem substF_allbound2805 {b:Nat}{s:TS}(hs:∀i,TBound2805 b (s i))
    (f:DFormula):FBound2805 b (substF s f):=by
  induction f generalizing b s with
  | eq x y=>exact ⟨substT_allbound2805 hs x,substT_allbound2805 hs y⟩
  | neg f ih=>exact ih hs
  | imp f g ih jh=>exact ⟨ih hs,jh hs⟩
  | all f ih | ex f ih=>exact ih (under_allbound2805 hs)

theorem normAt_bound2805 {d:Nat}{t:PATerm}(ht:TBound2805 d t):
    FBound2805 d (normAt2797 t):=by
  apply substF_allbound2805
  intro i
  cases i with
  | zero=>exact ht
  | succ i=>trivial

theorem graphAt_bound2805 {f:Nat→Nat}(G:StandardGraph f){d:Nat}{x y:PATerm}
    (hx:TBound2805 d x)(hy:TBound2805 d y):FBound2805 d (graphAt G x y):=by
  apply substF_allbound2805
  intro i
  cases i with
  | zero=>exact hx
  | succ i=>cases i with
    | zero=>exact hy
    | succ i=>trivial

theorem template_bound2805:FBound2805 1 diagTemplate2805:=by
  change FBound2805 2 (dand (graphAt diagGraph2805 (.var 1) (.var 0)) (.neg (normAt2797 (.var 0))))
  have hg:FBound2805 2 (graphAt diagGraph2805 (.var 1) (.var 0)):=
    graphAt_bound2805 _ (by change 1<2;omega) (by change 0<2;omega)
  have hp:FBound2805 2 (normAt2797 (.var 0)):=normAt_bound2805 (by change 0<2;omega)
  exact ⟨hg,hp⟩

theorem close_unary2805 (f:DFormula)(hf:FBound2805 1 f)(n:Nat):
    FBound2805 0 (instAny f (PATerm.numeral n)):=by
  change FBound2805 0 (substF (instMap (PATerm.numeral n)) f)
  apply substF_bound2805 (a:=1) _ hf
  intro i hi
  have e:i=0:=by omega
  subst i
  exact numeral_bound2805 _ _

theorem godel_closed2805:FBound2805 0 godel2805:=
  close_unary2805 diagTemplate2805 template_bound2805 _

theorem normCon_closed2805:FBound2805 0 normCon2797:=
  normAt_bound2805 (numeral_bound2805 _ _)

#print axioms substF_bound2805
#print axioms substF_allbound2805
#print axioms template_bound2805
#print axioms godel_closed2805
#print axioms normCon_closed2805
end ATG.PAResearch.L2781
