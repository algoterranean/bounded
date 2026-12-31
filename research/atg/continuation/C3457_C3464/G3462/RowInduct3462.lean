import History3462
namespace G3462
open G3446 ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open ATG.PAResearch.NativeDynamic2957
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

-- Old numeric env: i,q,b,n,T,Z. Strings W,V.
def rHeadBase:E:=add (add (free 1) (numeral 2)) (add (free 3) (numeral 2))
def rRank:E:=mul (add (free 1) (numeral 2)) (free 2)
def rBase(t i:E):E:=add rRank (mul i (add
  (add (add rHeadBase (mul (numeral 5) (succ t))) (mul (numeral 10) (succ t))) zero))
def rState(t i s:E):E:=add (rBase t i) s
def rInput(t i s:E):E:=add (rBase t i) (add (add (free 1) (numeral 2)) s)
def rHead(t i j p:E):E:=add (rBase t i) (add rHeadBase (add (mul j (succ t)) p))
def rCell(t i j p:E):E:=add (rBase t i)
  (add (add rHeadBase (mul (numeral 5) (succ t))) (mul (numeral 2) (add (mul j (succ t)) p)))

def rowInductFormula:Formula:=
  let i:=free 0; let T:=free 4; let Z:=free 5
  (imp (PaperI.NativeFormula.le i Z)
    (PaperI.NativeFormula.and
      (all (succ (free 1)) fun s=>PaperI.NativeFormula.iff (bit (rState T i s) 0) (bit (rState Z i s) 1))
      (PaperI.NativeFormula.and
        (all (succ (free 3)) fun s=>PaperI.NativeFormula.iff (bit (rInput T i s) 0) (bit (rInput Z i s) 1))
        (all (numeral 5) fun j=>imp (PaperI.NativeFormula.lt j (numeral 5))
          (all Z fun p=>
            PaperI.NativeFormula.and (PaperI.NativeFormula.iff (bit (rHead T i j p) 0) (bit (rHead Z i j p) 1))
             (PaperI.NativeFormula.and (PaperI.NativeFormula.iff (bit (rCell T i j p) 0) (bit (rCell Z i j p) 1))
              (PaperI.NativeFormula.iff (bit (succ (rCell T i j p)) 0) (bit (succ (rCell Z i j p)) 1)))))))) 0

def rowNum (M:Model)(q b n T Z:M.Num):NEnv M
  | 0=>q | 1=>b | 2=>n | 3=>T | _=>Z
def rowStr (M:Model)(W V:M.Str):SEnv M
  | 0=>W | _=>V

theorem rowInduct_exact (M:Model)(q b n T Z i:M.Num)(W V:M.Str):
    Eval M (ATG.TwoSorted.push i (rowNum M q b n T Z)) (rowStr M W V) rowInductFormula↔
      (M.le i Z→RowEqual M q b n T Z i W V):=by
  simp only [rowInductFormula,imp,PaperI.NativeFormula.le,PaperI.NativeFormula.lt,PaperI.NativeFormula.and,
    PaperI.NativeFormula.iff,free,bit,all,succ,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,
    PaperI.NativeFormula.zero,PaperI.NativeFormula.one,numeral,evalNumeral,
    rState,rInput,rHead,rCell,rBase,rRank,rHeadBase,
    Eval,ATG.TwoSorted.evalTerm,ATG.TwoSorted.push,rowNum,rowStr,
    stateAtI,inputAtI,headAtI,cellAtI,rowBaseI,rowSizeI,sc,ltI]
  apply imp_congr Iff.rfl
  constructor
  · rintro ⟨hs,hin,hw⟩
    refine ⟨fun s h=>⟨(hs s h).1,(hs s h).2⟩,fun s h=>⟨(hin s h).1,(hin s h).2⟩,?_,?_⟩
    · intro j p hj hp;exact ⟨(hw j hj.1 hj p hp).1.1,(hw j hj.1 hj p hp).1.2⟩
    · intro j p hj hp
      obtain ⟨_,⟨a,b⟩,⟨c,d⟩⟩:=hw j hj.1 hj p hp
      exact ⟨⟨a,b⟩,⟨c,d⟩⟩
  · intro h
    refine ⟨fun s hs=>⟨(h.state s hs).mp,(h.state s hs).mpr⟩,
      fun s hs=>⟨(h.input s hs).mp,(h.input s hs).mpr⟩,?_⟩
    intro j _ hj p hp
    obtain ⟨a,b⟩:=h.cell j p hj hp
    exact ⟨⟨(h.head j p hj hp).mp,(h.head j p hj hp).mpr⟩,⟨a.mp,a.mpr⟩,⟨b.mp,b.mpr⟩⟩

structure TraceOrder (M:Model):Prop where
  ltNext : ∀i z,ltI M i z→M.le (sc M i) z
  ltLe : ∀i z t,ltI M i z→M.le z t→ltI M i t
  succLe : ∀i,M.le i (sc M i)
  succNe : ∀i,sc M i≠i

variable {P:Structure}{M:Model}(B:Bridge P M)(C:SharpContext B)
include C in
theorem row_base_formula (q b n T Z:M.Num)(E W V F:M.Str)(a v:Bool)
    (hz:M.le Z T)(hW:History M q b n T E W F a)(hV:History M q b n Z E V F v):
    Eval M (ATG.TwoSorted.push M.zero (rowNum M q b n T Z)) (rowStr M W V) rowInductFormula:=
  (rowInduct_exact M q b n T Z M.zero W V).mpr (fun _=>
    rowZero M C.order C.moveArith q b n T Z W V hz
      (hW.shape _ (C.order.zero _)) (hV.shape _ (C.order.zero _)) hW.init hV.init)

include C in
theorem row_step_formula (O:TraceOrder M)(q b n T Z i:M.Num)(E W V F:M.Str)(a v:Bool)
    (hz:M.le Z T)(hW:History M q b n T E W F a)(hV:History M q b n Z E V F v)
    (h:Eval M (ATG.TwoSorted.push i (rowNum M q b n T Z)) (rowStr M W V) rowInductFormula):
    Eval M (ATG.TwoSorted.push (sc M i) (rowNum M q b n T Z)) (rowStr M W V) rowInductFormula:=by
  apply (rowInduct_exact M q b n T Z (sc M i) W V).mpr
  intro hb
  have hi:=C.rankOrder.succ_bound i Z hb
  have hEq:=(rowInduct_exact M q b n T Z i W V).mp h hi.1
  exact stepLiveUnique B C q b n T Z i E W V F a v hEq hi hz hb hW hV (O.ltLe _ _ _ hi hz)

include C in
theorem actual_trace_compare (O:TraceOrder M)
    {k:Nat}(x:Env P k)(ma mb:Map k)(car:Term k)
    (q b n T Z i:M.Num)(E W V F:M.Str)(a v:Bool)
    (hnEnv:nEnv B x ma=rowNum M q b n T Z)(hsEnv:sEnv B x mb=rowStr M W V)
    (hn:∀j,M.le (nEnv B x ma j) (B.num (value P car x)))
    (hs:∀j,M.le (M.length (sEnv B x mb j)) (B.num (value P car x)))
    (hbound:M.le i (B.num (value P car x)))(hi:M.le i Z)
    (hz:M.le Z T)(hW:History M q b n T E W F a)(hV:History M q b n Z E V F v):
    RowEqual M q b n T Z i W V:=by
  have h0:Eval M (ATG.TwoSorted.push M.zero (nEnv B x ma)) (sEnv B x mb) rowInductFormula:=by
    rw [hnEnv,hsEnv]
    exact row_base_formula B C q b n T Z E W V F a v hz hW hV
  have hstep:∀j,Eval M (ATG.TwoSorted.push j (nEnv B x ma)) (sEnv B x mb) rowInductFormula→
    Eval M (ATG.TwoSorted.push (M.add j M.one) (nEnv B x ma)) (sEnv B x mb) rowInductFormula:=by
    rw [hnEnv,hsEnv]
    exact fun j h=>row_step_formula B C O q b n T Z j E W V F a v hz hW hV h
  have h:=literal_num_induction B C.order C.carrier C.down C.sharp C.letrans C.leSucc C.succMag
    x ma mb car rowInductFormula hn hs h0 hstep i hbound
  rw [hnEnv,hsEnv] at h
  exact (rowInduct_exact M q b n T Z i W V).mp h hi

#print axioms rowInduct_exact
#print axioms row_base_formula
#print axioms row_step_formula
#print axioms actual_trace_compare
end
end G3462
