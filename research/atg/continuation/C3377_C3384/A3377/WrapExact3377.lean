import WrapDispatch3369
import DecodeSlot3372
namespace ATG.PAResearch.A3377
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2549 ATG.PAResearch.L2781 ATG.PAResearch.D3356
open ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.A3353 ATG.PAResearch.A3369
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

noncomputable def coreCnt (q:A.α):A.α:=affineI3356 A P (1018433,72) q
noncomputable def wrapQ (q:A.α):A.α:=A.add (num M 67) (coreCnt A P q)
noncomputable def localScan (a w v:A.α):A.α:=
  A.add (A.mul (num M 9) a) (A.add (A.mul (num M 3) w) v)
noncomputable def wrapOrdinal (x a w v:A.α):A.α:=
  A.add (num M 2412) (A.add (A.mul (num M 36) x) (localScan A P a w v))

-- Wrapper parameter environment [Q,b,q0,b0,E0,R0,...].
def coreTail (ρ:A.Env)(x w v:A.α):A.Env
 | 0=>ρ 2
 | 1=>ρ 3
 | 2=>ρ 4
 | 3=>ρ 5
 | 4=>x
 | 5=>w
 | 6=>v
 | _=>A.zero

def CoreRel (ρ:A.Env)(x w v:A.α)(o:RowVals A):Prop:=
  feval E (valsEnv A o (coreTail A ρ x w v)) coreRowD3364

def CoreReady (ρ:A.Env):Prop:=
  ∀x w v,ltP A x (coreCnt A P (ρ 2))→ltP A w (num M 3)→ltP A v (num M 3)→
    ∃o:RowVals A,CoreRel A P ρ x w v o∧leP A o.d (A.succ (coreCnt A P (ρ 2)))∧
      (∀i:Nat,i<6→leP A (actVal A o i) (num M 2))∧o.out=A.zero∧
      ∀u:RowVals A,CoreRel A P ρ x w v u→u=o

def fromWrapped (o:RowVals A)(d0:A.α):RowVals A:=
  ⟨d0,o.w0,o.w1,o.im,o.m0,o.m1,A.zero⟩

def Route (c d0 dest out:A.α):Prop:=
  (ltP A d0 c∧dest=A.add (num M 67) d0∧out=A.zero)∨
  (d0=c∧dest=num M 13∧out=num M 1)∨
  (d0=A.succ c∧dest=num M 24∧out=A.zero)

def wrapInnerEnv (o:RowVals A)(r:A.α)(ρ:A.Env)(x a w v d0:A.α):A.Env:=
  Arithmetic.push d0 (Arithmetic.push v (Arithmetic.push w (Arithmetic.push a
    (Arithmetic.push x (valsEnv A o (Arithmetic.push r ρ))))))

theorem innerCoreEnv (o:RowVals A)(r:A.α)(ρ:A.Env)(x a w v d0:A.α):
    coreInputEnv A (wrapInnerEnv A o r ρ x a w v d0)=
      valsEnv A (fromWrapped A o d0) (coreTail A ρ x w v):=by
  funext i;rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl

include P in
theorem coreBodyExact (o:RowVals A)(r:A.α)(ρ:A.Env)(x a w v d0:A.α):
    feval E (wrapInnerEnv A o r ρ x a w v d0) coreWrapBodyD↔
      r=wrapOrdinal A P x a w v∧ltP A x (coreCnt A P (ρ 2))∧
      ltP A a (num M 4)∧ltP A w (num M 3)∧ltP A v (num M 3)∧
      CoreRel A P ρ x w v (fromWrapped A o d0)∧Route A P (coreCnt A P (ρ 2)) d0 o.d o.out:=by
  rw [coreWrapBodyExact A P,innerCoreEnv A,coreRouteExact A P]
  rfl

include P in
theorem coreWrapExact (o:RowVals A)(r:A.α)(ρ:A.Env):
    RowRel A P coreWrapD r ρ o↔
      ∃x a w v d0,r=wrapOrdinal A P x a w v∧ltP A x (coreCnt A P (ρ 2))∧
      ltP A a (num M 4)∧ltP A w (num M 3)∧ltP A v (num M 3)∧
      CoreRel A P ρ x w v (fromWrapped A o d0)∧Route A P (coreCnt A P (ρ 2)) d0 o.d o.out:=by
  unfold RowRel coreWrapD
  change (∃x a w v d0,feval E (wrapInnerEnv A o r ρ x a w v d0) coreWrapBodyD)↔_
  simp only [coreBodyExact A P]

include P in
theorem wrappedExact (o:RowVals A)(r:A.α)(ρ:A.Env):
    RowRel A P wrappedRowsD r ρ o↔RowRel A P staticRowsD r ρ o∨RowRel A P coreWrapD r ρ o:=by
  unfold RowRel wrappedRowsD
  rw [Arithmetic.dor_eval]

#print axioms innerCoreEnv
#print axioms coreBodyExact
#print axioms coreWrapExact
#print axioms wrappedExact
end ATG.PAResearch.A3377
