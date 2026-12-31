import PackAll3369
import StaticData3369
import ClosedRow3364
namespace ATG.PAResearch.A3369
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2549 ATG.PAResearch.L2781 ATG.PAResearch.D3356 ATG.PAResearch.D3364
open ATG.PAResearch.NativeDynamic2957
open Arithmetic (feval teval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- Wrapped row graph visible [dest,six actions,row ordinal,Q,b,q,b0,E0,R0].
-- Q is compiled state count, b is target width; q,b0,E0,R0 are original fields.
def staticTag (i:Nat):Nat := (staticPackedData3369[i]?.getD 0)/729
def staticAction (i j:Nat):Nat := (staticPackedData3369[i]?.getD 0)/3^(5-j)%3

def staticDestT (i:Nat):PATerm :=
  if staticTag i<68 then coeffT3356 (staticTag i)
  else if staticTag i=68 then .var 8 else .succ (.var 8)

noncomputable def staticDestV (Q:A.α)(i:Nat):A.α :=
  if staticTag i<68 then num M (staticTag i)
  else if staticTag i=68 then Q else A.succ Q

noncomputable def staticVals (Q:A.α)(i:Nat):RowVals A :=
  ⟨staticDestV A P Q i,num M (staticAction i 0),num M (staticAction i 1),
    num M (staticAction i 2),num M (staticAction i 3),num M (staticAction i 4),num M (staticAction i 5)⟩

def outEqStaticD (i:Nat):DFormula:=
  dand (.eq (.var 0) (staticDestT i))
    (dand (.eq (.var 1) (coeffT3356 (staticAction i 0)))
      (dand (.eq (.var 2) (coeffT3356 (staticAction i 1)))
        (dand (.eq (.var 3) (coeffT3356 (staticAction i 2)))
          (dand (.eq (.var 4) (coeffT3356 (staticAction i 3)))
            (dand (.eq (.var 5) (coeffT3356 (staticAction i 4)))
              (.eq (.var 6) (coeffT3356 (staticAction i 5))))))))

def staticCaseD (i:Nat):DFormula :=
  dand (.eq (.var 7) (coeffT3356 i)) (outEqStaticD i)

def staticRowsD : DFormula := orDList ((List.range 2412).map staticCaseD)

include P in
theorem staticDestExact (ρ:A.Env)(i:Nat):teval E ρ (staticDestT i)=staticDestV A P (ρ 8) i:=by
  unfold staticDestT staticDestV
  split
  · rw [coeffTExact3356 A P]
  · split <;> rfl

include P in
theorem staticCaseExact (v:RowVals A)(r:A.α)(ρ:A.Env)(i:Nat):
    feval E (valsEnv A v (Arithmetic.push r ρ)) (staticCaseD i)↔
      r=num M i∧v=staticVals A P (ρ 0) i:=by
  unfold staticCaseD outEqStaticD
  simp only [Arithmetic.dand_eval]
  change ((r=teval E _ (coeffT3356 i))∧
    v.d=teval E _ (staticDestT i)∧v.w0=teval E _ (coeffT3356 (staticAction i 0))∧
    v.w1=teval E _ (coeffT3356 (staticAction i 1))∧v.im=teval E _ (coeffT3356 (staticAction i 2))∧
    v.m0=teval E _ (coeffT3356 (staticAction i 3))∧v.m1=teval E _ (coeffT3356 (staticAction i 4))∧
    v.out=teval E _ (coeffT3356 (staticAction i 5)))↔_
  simp only [coeffTExact3356 A P,staticDestExact A P]
  change (r=num M i∧v.d=staticDestV A P (ρ 0) i∧_)↔_
  cases v
  simp [staticVals,RowVals.mk.injEq]

include P in
theorem staticRowsExact (v:RowVals A)(r:A.α)(ρ:A.Env):
    RowRel A P staticRowsD r ρ v↔∃i:Nat,i<2412∧r=num M i∧v=staticVals A P (ρ 0) i:=by
  unfold RowRel staticRowsD
  rw [orDListExact A P]
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨f,⟨i,hi,rfl⟩,hf⟩
    exact ⟨i,hi,(staticCaseExact A P v r ρ i).mp hf⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨staticCaseD i,⟨i,hi,rfl⟩,(staticCaseExact A P v r ρ i).mpr h⟩

include P in
theorem staticLegalUnique (q r:A.α)(ρ:A.Env)(hρ:ρ 0=q)
    (hq:leP A (num M 67) q)(hr:ltP A r (num M 2412)):
    LegalUniqueRow A P staticRowsD q r ρ:=by
  obtain ⟨i,hi,he⟩:=finiteIndex2973 A P r 2412 (lt_le A _ _ hr)
  have hi':i<2412:=by
    by_contra hh
    have h:i=2412:=by omega
    rw [h] at he
    exact lt_irrefl A C _ (he ▸ hr)
  let v:=staticVals A P q i
  refine ⟨v,(staticRowsExact A P v r ρ).mpr ⟨i,hi',he,by rw [hρ]⟩,?_,?_,?_⟩
  · change leP A (staticDestV A P q i) (A.succ q)
    unfold staticDestV
    split
    · rename_i ht
      exact le_trans A C _ _ _ (le_trans A C _ _ _ (numMono2965 A P _ _ (by omega)) hq)
        (lt_le A _ _ (lt_self_succ A C q))
    · split
      · exact lt_le A _ _ (lt_self_succ A C q)
      · exact le_refl A C _
  · intro j hj
    have hmod:staticAction i j<3:=Nat.mod_lt _ (by decide)
    have hh:actVal A v j=num M (staticAction i j):=by
      interval_cases j <;> rfl
    rw [hh]
    exact numMono2965 A P _ _ (by omega)
  · intro u hu
    obtain ⟨k,hk,hke,hev⟩:=(staticRowsExact A P u r ρ).mp hu
    have hk':k=i:=numInj2981 A P (hke.symm.trans he)
    simpa [hρ,hk',v] using hev

-- Dynamic wrapper: existential decoded x,a,w,v and core destination d0.
-- Innermost vars [d0,v,w,a,x,wrapperDest,wr0,wr1,im,m0,m1,out,r,Q,b,q,b0,E0,R0].
def coreCountT : PATerm:=affineT3356 (1018433,72) (.var 15)

def coreMapWrap : TS
 | 0=>.var 0
 | 1=>.var 6
 | 2=>.var 7
 | 3=>.var 8
 | 4=>.var 9
 | 5=>.var 10
 | 6=>.zero
 | 7=>.var 15
 | 8=>.var 16
 | 9=>.var 17
 | 10=>.var 18
 | 11=>.var 4
 | 12=>.var 2
 | 13=>.var 1
 | _=>.zero

def wrapOrdinalT : PATerm :=
  .add (coeffT3356 2412)
    (.add (.mul (coeffT3356 36) (.var 4))
      (.add (.mul (coeffT3356 9) (.var 3)) (.add (.mul (coeffT3356 3) (.var 2)) (.var 1))))

def coreRouteD : DFormula :=
  dor (dand (dlt (.var 0) coreCountT)
    (dand (.eq (.var 5) (.add (coeffT3356 67) (.var 0))) (.eq (.var 11) .zero)))
    (dor (dand (.eq (.var 0) coreCountT)
      (dand (.eq (.var 5) (coeffT3356 13)) (.eq (.var 11) (coeffT3356 1))))
      (dand (.eq (.var 0) (.succ coreCountT))
        (dand (.eq (.var 5) (coeffT3356 24)) (.eq (.var 11) .zero))))

def coreWrapBodyD : DFormula :=
  dand (.eq (.var 12) wrapOrdinalT)
    (dand (dlt (.var 4) coreCountT)
      (dand (dlt (.var 3) (coeffT3356 4))
        (dand (dlt (.var 2) (coeffT3356 3))
          (dand (dlt (.var 1) (coeffT3356 3))
            (dand (substF coreMapWrap coreRowD3364) coreRouteD)))))

def coreWrapD : DFormula := .ex (.ex (.ex (.ex (.ex coreWrapBodyD))))

def wrappedRowsD : DFormula := dor staticRowsD coreWrapD

-- Exact physical wrapper route on all internal destinations, with no
-- arbitrary input sign semantics inferred from this local relation.
include P in
theorem coreRouteExact (ρ:A.Env):
    feval E ρ coreRouteD↔
      (ltP A (ρ 0) (affineI3356 A P (1018433,72) (ρ 15))∧
        ρ 5=A.add (num M 67) (ρ 0)∧ρ 11=A.zero)∨
      (ρ 0=affineI3356 A P (1018433,72) (ρ 15)∧ρ 5=num M 13∧ρ 11=num M 1)∨
      (ρ 0=A.succ (affineI3356 A P (1018433,72) (ρ 15))∧ρ 5=num M 24∧ρ 11=A.zero):=by
  unfold coreRouteD
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
  change (ltP A (ρ 0) (teval E ρ coreCountT)∧
        ρ 5=A.add (teval E ρ (coeffT3356 67)) (ρ 0)∧ρ 11=A.zero)∨
      (ρ 0=teval E ρ coreCountT∧ρ 5=teval E ρ (coeffT3356 13)∧ρ 11=teval E ρ (coeffT3356 1))∨
      (ρ 0=A.succ (teval E ρ coreCountT)∧ρ 5=teval E ρ (coeffT3356 24)∧ρ 11=A.zero)↔_
  simp only [coreCountT,affineTExact3356 A P,coeffTExact3356 A P]
  rfl

def coreInputEnv (ρ:A.Env):A.Env
 | 0=>ρ 0
 | 1=>ρ 6
 | 2=>ρ 7
 | 3=>ρ 8
 | 4=>ρ 9
 | 5=>ρ 10
 | 6=>A.zero
 | 7=>ρ 15
 | 8=>ρ 16
 | 9=>ρ 17
 | 10=>ρ 18
 | 11=>ρ 4
 | 12=>ρ 2
 | 13=>ρ 1
 | _=>A.zero

include P in
theorem coreMapExact (ρ:A.Env):Arithmetic.envT E ρ coreMapWrap=coreInputEnv A ρ:=by
  funext i
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> rfl

include P in
theorem coreWrapBodyExact (ρ:A.Env):
    feval E ρ coreWrapBodyD↔
      ρ 12=A.add (num M 2412) (A.add (A.mul (num M 36) (ρ 4))
        (A.add (A.mul (num M 9) (ρ 3)) (A.add (A.mul (num M 3) (ρ 2)) (ρ 1)))) ∧
      ltP A (ρ 4) (affineI3356 A P (1018433,72) (ρ 15)) ∧
      ltP A (ρ 3) (num M 4)∧ltP A (ρ 2) (num M 3)∧ltP A (ρ 1) (num M 3)∧
      feval E (coreInputEnv A ρ) coreRowD3364∧feval E ρ coreRouteD:=by
  unfold coreWrapBodyD
  simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.substF_eval,coreMapExact A P]
  change (ρ 12=teval E ρ wrapOrdinalT∧ltP A (ρ 4) (teval E ρ coreCountT)∧
    ltP A (ρ 3) (teval E ρ (coeffT3356 4))∧ltP A (ρ 2) (teval E ρ (coeffT3356 3))∧
    ltP A (ρ 1) (teval E ρ (coeffT3356 3))∧feval E (coreInputEnv A ρ) coreRowD3364∧feval E ρ coreRouteD)↔_
  have he:teval E ρ wrapOrdinalT=A.add (num M 2412) (A.add (A.mul (num M 36) (ρ 4))
        (A.add (A.mul (num M 9) (ρ 3)) (A.add (A.mul (num M 3) (ρ 2)) (ρ 1)))):=by
    unfold wrapOrdinalT
    simp only [Arithmetic.teval,coeffTExact3356 A P];rfl
  rw [he]
  simp only [coreCountT,affineTExact3356 A P,coeffTExact3356 A P]
  rfl

#print axioms coreMapExact
#print axioms coreWrapBodyExact
#print axioms staticDestExact
#print axioms staticCaseExact
#print axioms staticRowsExact
#print axioms staticLegalUnique
#print axioms coreRouteExact
end ATG.PAResearch.A3369
