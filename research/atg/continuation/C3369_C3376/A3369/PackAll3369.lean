import AllRank3361
import SearchPack3353
namespace ATG.PAResearch.A3369
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3353 ATG.PAResearch.A3361
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

structure RowVals (A:Arithmetic) where
  d:A.α
  w0:A.α
  w1:A.α
  im:A.α
  m0:A.α
  m1:A.α
  out:A.α

def valsEnv (v:RowVals A)(ρ:A.Env):A.Env :=
  Arithmetic.push v.d (Arithmetic.push v.w0 (Arithmetic.push v.w1
   (Arithmetic.push v.im (Arithmetic.push v.m0 (Arithmetic.push v.m1 (Arithmetic.push v.out ρ))))))

def actVal (v:RowVals A)(i:Nat):A.α := valsEnv A v (fun _=>A.zero) (i+1)

theorem valsEnvAct (v:RowVals A)(ρ:A.Env)(i:Nat)(hi:i<6):
    valsEnv A v ρ (i+1)=actVal A v i:=by
  interval_cases i <;> rfl

def smallT : Nat→PATerm
 | 0=>.zero
 | n+1=>.succ (smallT n)

include P in
theorem smallTExact (n:Nat)(ρ:A.Env):Arithmetic.teval E ρ (smallT n)=num M n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change A.succ (Arithmetic.teval E ρ (smallT n))=num M (n+1)
    rw [ih,numSucc2973 A P]

def orDList : List DFormula→DFormula
 | [] => .neg (.eq .zero .zero)
 | f::fs=>dor f (orDList fs)

include P in
theorem orDListExact (fs:List DFormula)(ρ:A.Env):
    feval E ρ (orDList fs)↔∃f∈fs,feval E ρ f:=by
  induction fs with
  | nil=>simp [orDList,Arithmetic.feval]
  | cons f fs ih=>
    rw [orDList,Arithmetic.dor_eval,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨g,hg,h⟩)
      · exact ⟨f,Or.inl rfl,h⟩
      · exact ⟨g,Or.inr hg,h⟩
    · rintro ⟨g,hg,h⟩
      rcases hg with rfl|hg
      · exact Or.inl h
      · exact Or.inr ⟨g,hg,h⟩

-- Inner env [dest, six actions, local j, physical row r, Q, b, ...].
def destCellMap : TS
 | 0=>.var 7
 | 1=>.var 0
 | 2=>.var 10
 | n+3=>.var (n+11)

def actionCaseD (i:Nat):DFormula :=
  dor (dand (.eq (.var 7) (.add (.var 10) (smallT (2*i))))
      (.eq (.var (i+1)) (smallT 2)))
    (dand (.eq (.var 7) (.add (.var 10) (smallT (2*i+1))))
      (.eq (.var (i+1)) (smallT 1)))

def outputCellD : DFormula :=
  dor (substF destCellMap rankCellD) (orDList ((List.range 6).map actionCaseD))

def OutputCell (v:RowVals A)(b j:A.α):Prop :=
  numericRankBit A P b v.d j∨
    ∃i:Nat,i<6∧
      ((j=A.add b (num M (2*i))∧actVal A v i=num M 2)∨
       (j=A.add b (num M (2*i+1))∧actVal A v i=num M 1))

include P in
theorem outputCellExact (v:RowVals A)(j r:A.α)(ρ:A.Env):
    feval E (valsEnv A v (Arithmetic.push j (Arithmetic.push r ρ))) outputCellD↔OutputCell A P v (ρ 1) j:=by
  let ξ:=valsEnv A v (Arithmetic.push j (Arithmetic.push r ρ))
  unfold outputCellD OutputCell
  rw [Arithmetic.dor_eval,Arithmetic.substF_eval,orDListExact A P]
  have hmap:Arithmetic.envT E ξ destCellMap=
    Arithmetic.push j (Arithmetic.push v.d (Arithmetic.push (ρ 1) (fun n=>ρ (n+2)))):=by
    funext n;rcases n with _|_|_|n <;> rfl
  rw [hmap]
  have hdest:=rankCellExact A P (ρ 1) v.d j (fun n=>ρ (n+2))
  change (feval E _ rankCellD∨_)↔_
  apply or_congr hdest
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨f,⟨i,hi,rfl⟩,hf⟩
    refine ⟨i,hi,?_⟩
    unfold actionCaseD at hf
    rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval] at hf
    change ((j=A.add (ρ 1) (Arithmetic.teval E ξ (smallT (2*i)))∧
       ξ (i+1)=Arithmetic.teval E ξ (smallT 2))∨
      (j=A.add (ρ 1) (Arithmetic.teval E ξ (smallT (2*i+1)))∧
       ξ (i+1)=Arithmetic.teval E ξ (smallT 1))) at hf
    simp only [smallTExact A P] at hf
    rw [show ξ (i+1)=actVal A v i from valsEnvAct A v _ i hi] at hf
    exact hf
  · rintro ⟨i,hi,h⟩
    refine ⟨actionCaseD i,⟨i,hi,rfl⟩,?_⟩
    unfold actionCaseD
    rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval]
    change ((j=A.add (ρ 1) (Arithmetic.teval E ξ (smallT (2*i)))∧
       ξ (i+1)=Arithmetic.teval E ξ (smallT 2))∨
      (j=A.add (ρ 1) (Arithmetic.teval E ξ (smallT (2*i+1)))∧
       ξ (i+1)=Arithmetic.teval E ξ (smallT 1)))
    simp only [smallTExact A P]
    rw [show ξ (i+1)=actVal A v i from valsEnvAct A v _ i hi]
    exact h

-- Input graph f free [dest, six actions, physical row r, Q,b,...].
-- Existentially bind seven outputs; final innermost ordering is as above.
def skipLocalMap : TS
 | n=>.var (if n<7 then n else n+1)

def ex7 (f:DFormula):DFormula := .ex (.ex (.ex (.ex (.ex (.ex (.ex f))))))

def rowBitD (f:DFormula):DFormula :=
  ex7 (dand (substF skipLocalMap f) outputCellD)

include P in
theorem skipLocalExact (v:RowVals A)(j r:A.α)(ρ:A.Env):
    Arithmetic.envT E (valsEnv A v (Arithmetic.push j (Arithmetic.push r ρ))) skipLocalMap=
      valsEnv A v (Arithmetic.push r ρ):=by
  funext n
  rcases n with _|_|_|_|_|_|_|n <;> rfl

include P in
theorem rowBitExact (f:DFormula)(j r:A.α)(ρ:A.Env):
    feval E (Arithmetic.push j (Arithmetic.push r ρ)) (rowBitD f)↔
      ∃v:RowVals A,feval E (valsEnv A v (Arithmetic.push r ρ)) f∧OutputCell A P v (ρ 1) j:=by
  unfold rowBitD ex7
  change (∃out m1 m0 im w1 w0 d, feval E (valsEnv A ⟨d,w0,w1,im,m0,m1,out⟩ (Arithmetic.push j (Arithmetic.push r ρ))) (dand _ _))↔_
  constructor
  · rintro ⟨out,m1,m0,im,w1,w0,d,h⟩
    rw [Arithmetic.dand_eval,Arithmetic.substF_eval,skipLocalExact A P,outputCellExact A P] at h
    exact ⟨⟨d,w0,w1,im,m0,m1,out⟩,h⟩
  · rintro ⟨⟨d,w0,w1,im,m0,m1,out⟩,h⟩
    refine ⟨out,m1,m0,im,w1,w0,d,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.substF_eval,skipLocalExact A P,outputCellExact A P]
    exact h

#print axioms valsEnvAct
#print axioms smallTExact
#print axioms orDListExact
#print axioms outputCellExact
#print axioms skipLocalExact
#print axioms rowBitExact
end ATG.PAResearch.A3369
namespace ATG.PAResearch.A3369
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3353 ATG.PAResearch.A3361
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem numericRankOffsetLt (b z j:A.α)(h:numericRankBit A P b z j):ltP A j b:=by
  obtain ⟨k,he,_⟩:=h
  exact ⟨k,by rwa [(C).addS]⟩

include P in
theorem outputDest (v:RowVals A)(b j:A.α)(hj:ltP A j b):
    OutputCell A P v b j↔numericRankBit A P b v.d j:=by
  constructor
  · rintro (h|⟨i,_,h|h⟩)
    · exact h
    · exact False.elim (lt_not_le A C _ _ hj (h.1.symm ▸ add_ge_left A b (num M (2*i))))
    · exact False.elim (lt_not_le A C _ _ hj (h.1.symm ▸ add_ge_left A b (num M (2*i+1))))
  · exact Or.inl

include P in
theorem offsetNumInj (b:A.α)(i j:Nat)(h:A.add b (num M i)=A.add b (num M j)):i=j:=
  numInj2981 A P (add_cancel_left A C _ _ b h)

include P in
theorem outputHigh (v:RowVals A)(b:A.α)(i:Nat)(hi:i<6):
    OutputCell A P v b (A.add b (num M (2*i)))↔actVal A v i=num M 2:=by
  constructor
  · rintro (h|⟨k,hk,h|h⟩)
    · exact False.elim (lt_not_le A C _ _ (numericRankOffsetLt A P _ _ _ h) (add_ge_left A _ _))
    · have he:=offsetNumInj A P b (2*i) (2*k) h.1
      have hk':k=i:=by omega
      exact hk' ▸ h.2
    · have he:=offsetNumInj A P b (2*i) (2*k+1) h.1
      omega
  · intro h
    exact Or.inr ⟨i,hi,Or.inl ⟨rfl,h⟩⟩

include P in
theorem outputLow (v:RowVals A)(b:A.α)(i:Nat)(hi:i<6):
    OutputCell A P v b (A.add b (num M (2*i+1)))↔actVal A v i=num M 1:=by
  constructor
  · rintro (h|⟨k,hk,h|h⟩)
    · exact False.elim (lt_not_le A C _ _ (numericRankOffsetLt A P _ _ _ h) (add_ge_left A _ _))
    · have he:=offsetNumInj A P b (2*i+1) (2*k) h.1
      omega
    · have he:=offsetNumInj A P b (2*i+1) (2*k+1) h.1
      have hk':k=i:=by omega
      exact hk' ▸ h.2
  · intro h
    exact Or.inr ⟨i,hi,Or.inr ⟨rfl,h⟩⟩

def RowRel (f:DFormula)(r:A.α)(ρ:A.Env)(v:RowVals A):Prop :=
  feval E (valsEnv A v (Arithmetic.push r ρ)) f

def LegalUniqueRow (f:DFormula)(q r:A.α)(ρ:A.Env):Prop :=
  ∃v:RowVals A,RowRel A P f r ρ v∧leP A v.d (A.succ q)∧
    (∀i:Nat,i<6→leP A (actVal A v i) (num M 2))∧
    ∀u:RowVals A,RowRel A P f r ρ u→u=v

include P in
theorem rowBitBy (f:DFormula)(j r:A.α)(ρ:A.Env)(v:RowVals A)
    (hv:RowRel A P f r ρ v)
    (hu:∀u:RowVals A,RowRel A P f r ρ u→u=v):
    feval E (Arithmetic.push j (Arithmetic.push r ρ)) (rowBitD f)↔OutputCell A P v (ρ 1) j:=by
  rw [rowBitExact A P]
  constructor
  · rintro ⟨u,hr,hb⟩
    exact hu u hr ▸ hb
  · intro h
    exact ⟨v,hv,h⟩

-- Actual all-model code existence for ANY literal row graph with bounded,
-- total unique destinations/actions. No rank witness or code-bit graph
-- premises are needed: both are constructed in this theorem.
include P in
theorem packFromRows (q:A.α)(f:DFormula)(ρ:A.Env)(hρ:ρ 0=q)
    (hbρ:ρ 1=(M).length (A.succ q))(hq:leP A (oneA A) q)
    (hRows:∀r,ltP A r (cnt A P q)→LegalUniqueRow A P f q r ρ):
    ∃b R W,b=(M).length (A.succ q)∧RankLocal3229 A P q b R∧
      Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then W else R) (staticFormula .search)∧
      (M).length W=A.succ (area A P q b)∧
      (∀r j,ltP A r (cnt A P q)→ltP A j (stride A P b)→
       ((M).bit (addr A P q b r j) W↔feval E (Arithmetic.push j (Arithmetic.push r ρ)) (rowBitD f))):=by
  obtain ⟨b,R,hb,hR,hBits⟩:=rankValidAll A P q
  have heρ:ρ 1=b:=hbρ.trans hb.symm
  have hDest:∀r,ltP A r (cnt A P q)→∃z,leP A z (A.succ q)∧
      ∀j,ltP A j b→(feval E (Arithmetic.push j (Arithmetic.push r ρ)) (rowBitD f)↔
        (M).bit (A.add (A.mul z b) j) R):=by
    intro r hr
    obtain ⟨v,hv,hd,_,hu⟩:=hRows r hr
    refine ⟨v.d,hd,?_⟩
    intro j hj
    have hh:=rowBitBy A P f j r ρ v hv hu
    rw [heρ] at hh
    exact hh.trans ((outputDest A P v b j hj).trans (hBits v.d j ((lt_succ_le A C _ _).mpr hd) hj).symm)
  have hAct:∀r,ltP A r (cnt A P q)→∀j,ltP A j (num M 6)→
      ¬(feval E (Arithmetic.push (actionLocal A P b j) (Arithmetic.push r ρ)) (rowBitD f)∧
        feval E (Arithmetic.push (A.succ (actionLocal A P b j)) (Arithmetic.push r ρ)) (rowBitD f)):=by
    intro r hr j hj hp
    obtain ⟨v,hv,_,_,hu⟩:=hRows r hr
    obtain ⟨i,hi,he⟩:=finiteIndex2973 A P j 6 (lt_le A _ _ hj)
    have hi':i<6:=by
      by_contra hn
      have h:i=6:=by omega
      exact (lt_irrefl A C _ ((he.trans (congrArg (num M) h)) ▸ hj))
    subst j
    have hH:actionLocal A P b (num M i)=A.add b (num M (2*i)):=by
      unfold actionLocal;rw [←numMul2981 A P]
    have hL:A.succ (actionLocal A P b (num M i))=A.add b (num M (2*i+1)):=by
      rw [hH,numSucc2973 A P,(C).addS]
    obtain ⟨hh,hl⟩:=hp
    rw [hH] at hh
    rw [hL] at hl
    have hbh:=rowBitBy A P f (A.add b (num M (2*i))) r ρ v hv hu
    have hbl:=rowBitBy A P f (A.add b (num M (2*i+1))) r ρ v hv hu
    rw [heρ] at hbh hbl
    have h2:actVal A v i=num M 2:=(outputHigh A P v b i hi').mp (hbh.mp hh)
    have h1:actVal A v i=num M 1:=(outputLow A P v b i hi').mp (hbl.mp hl)
    have hn:=numInj2981 A P (h2.symm.trans h1)
    omega
  obtain ⟨W,hStatic,hLen,hWordBits⟩:=literalSearchPack A P q b R (rowBitD f) ρ hρ hq hR hDest hAct
  exact ⟨b,R,W,hb,hR,hStatic,hLen,hWordBits⟩

#print axioms numericRankOffsetLt
#print axioms outputDest
#print axioms offsetNumInj
#print axioms outputHigh
#print axioms outputLow
#print axioms rowBitBy
#print axioms packFromRows
end ATG.PAResearch.A3369
