import StrictOffsets3531
namespace ATG.PAResearch.Z3531
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.Z3523
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval beta)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "push" => Arithmetic.push

noncomputable def unaryDest3531(q z:A.α):A.α:=if ltP A z q then z else A.zero
include P in
theorem rowLenUnary3531(q z:A.α):rowLen3523 A P q z=A.add (num M 16) (A.mul (num M 2) (unaryDest3531 A q z)):=by
 unfold rowLen3523 unaryDest3531
 split <;> simp_all [(C).mul0]

-- Free [idx,L,R,q,b,e,da,dc,oa,oc].
-- Witnesses r,z,u,d,j -> [j,d,u,z,r,idx,L,R,q,b,e,da,dc,oa,oc].
def fullRowMap3531:TS:=fun k=>match k with
 |0=>.var 0|1=>.var 3|2=>.var 8|3=>.var 9|4=>.var 10|5=>.var 4|_=>.var 1
def unaryDestD3531(q z d:PATerm):DFormula:=
 dor (dand (dlt z q) (.eq d z)) (dand (.neg (dlt z q)) (.eq d .zero))
include P in
theorem unaryDestExact3531(ρ:A.Env)(q z d:PATerm):
 feval E ρ (unaryDestD3531 q z d)↔teval E ρ d=unaryDest3531 A (teval E ρ q) (teval E ρ z):=by
 unfold unaryDestD3531 unaryDest3531
 simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
 change ((ltP A (teval E ρ z) (teval E ρ q)∧teval E ρ d=teval E ρ z)∨(¬feval E ρ (dlt z q)∧teval E ρ d=A.zero))↔_
 rw [Arithmetic.dlt_eval E H]
 change ((ltP A (teval E ρ z) (teval E ρ q)∧teval E ρ d=teval E ρ z)∨
   (¬ltP A (teval E ρ z) (teval E ρ q)∧teval E ρ d=A.zero))↔_
 by_cases h:ltP A (teval E ρ z) (teval E ρ q)<;>simp [h]

def wholeBitMatrix3531:DFormula:=
 dand (dlt (.var 4) (.var 7))
 (dand (dbeta (.var 11) (.var 12) (.var 4) (.var 3))
 (dand (dbeta (.var 13) (.var 14) (.var 4) (.var 2))
 (dand (unaryDestD3531 (.var 8) (.var 3) (.var 1))
 (dand (dlt (.var 0) (.add (coeffT3356 16) (.mul (coeffT3356 2) (.var 1))))
 (dand (.eq (.add (.add (.var 2) (.var 0)) (.succ (.var 5))) (.var 6))
 (substF fullRowMap3531 rowBitD3523))))))
def wholeBitD3531:DFormula:=.ex (.ex (.ex (.ex (.ex wholeBitMatrix3531))))
def wholeEnv3531(L R q b e da dc oa oc:A.α):A.Env:=fun k=>match k with
 |0=>L|1=>R|2=>q|3=>b|4=>e|5=>da|6=>dc|7=>oa|_=>oc

def WholeBit3531(L R q b e da dc oa oc idx:A.α):Prop:=
 ∃r,ltP A r R∧∃j,ltP A j (rowLen3523 A P q (beta E da dc r))∧
 A.add (A.add (beta E oa oc r) j) (A.succ idx)=L∧
 RowBit3523 A P j (beta E da dc r) q b e r (unaryDest3531 A q (beta E da dc r))

include P in
theorem wholeBitExact3531(L R q b e da dc oa oc idx:A.α):
 feval E (push idx (wholeEnv3531 A L R q b e da dc oa oc)) wholeBitD3531↔
 WholeBit3531 A P L R q b e da dc oa oc idx:=by
 unfold wholeBitD3531 WholeBit3531
 change (∃r z u d j,feval E (push j (push d (push u (push z (push r (push idx (wholeEnv3531 A L R q b e da dc oa oc))))))) wholeBitMatrix3531)↔_
 unfold wholeBitMatrix3531
 simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dbeta_eval E H,unaryDestExact3531 A P,
   Arithmetic.substF_eval,rowBitExact3523 A P,Arithmetic.teval,coeffTExact3356 A P,Arithmetic.envT,fullRowMap3531,
   Arithmetic.push,wholeEnv3531]
 constructor
 · rintro ⟨r,z,u,d,j,hr,hz,hu,hd,hj,he,hbit⟩
   change z=beta E da dc r at hz;subst z
   change u=beta E oa oc r at hu;subst u
   change d=unaryDest3531 A q (beta E da dc r) at hd;subst d
   exact ⟨r,hr,j,by rwa [rowLenUnary3531 A P],he,hbit⟩
 · rintro ⟨r,hr,j,hj,he,hbit⟩
   exact ⟨r,_,_,_,j,hr,rfl,rfl,rfl,by simpa only [rowLenUnary3531 A P] using hj,he,hbit⟩

-- Actual marked numerical p exists in arbitrary PA, with the literal
-- MSB-first payload bit rule of every original static source row.
include P in
theorem actualWholeBits3531(R q b e da dc oa oc:A.α):
 ∃p,(M).length p=A.succ (beta E oa oc R)∧(M).bit (beta E oa oc R) p∧
 ∀idx,ltP A idx (beta E oa oc R)→
  ((M).bit idx p↔WholeBit3531 A P (beta E oa oc R) R q b e da dc oa oc idx):=by
 obtain ⟨p,hl,hb,hm⟩:=actual_marked_comprehension A P wholeBitD3531 (beta E oa oc R)
   (wholeEnv3531 A (beta E oa oc R) R q b e da dc oa oc)
 exact ⟨p,hl,hm,fun idx hi=>(hb idx hi).trans (wholeBitExact3531 A P _ _ _ _ _ _ _ _ _ _)⟩

#print axioms rowLenUnary3531
#print axioms unaryDestExact3531
#print axioms wholeBitExact3531
#print axioms actualWholeBits3531
end ATG.PAResearch.Z3531

namespace ATG.PAResearch.Z3531
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3523
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (beta)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- This is the complete represented program expansion, not only a
-- single row or a standard-external table. Every offset and bit rule
-- uses literal source rank/destination/action addresses.
def Expanded3531(q b e R p:A.α):Prop:=
 ∃da dc oa oc,
 let count:=A.mul q (num M 36)
 let L:=beta E oa oc count
 (∀r,ltP A r count→SearchDest3523 A P q b e R r (beta E da dc r))∧
 Offsets3523 A P da dc q count oa oc∧
 (M).length p=A.succ L∧(M).bit L p∧
 ∀idx,ltP A idx L→((M).bit idx p↔WholeBit3531 A P L count q b e da dc oa oc idx)

include P in
theorem actualExpanded3531(q b e R:A.α)
 (hs:Eval M (fun j=>if j=0 then q else b) (fun j=>if j=0 then e else R) (staticFormula .search)):
 ∃p,Expanded3531 A P q b e R p:=by
 obtain ⟨da,dc,hd⟩:=actualDestTable3523 A P q b e R hs
 obtain ⟨oa,oc,ho⟩:=actualOffsets3523 A P (A.mul q (num M 36)) da dc q
 obtain ⟨p,hl,hm,hb⟩:=actualWholeBits3531 A P (A.mul q (num M 36)) q b e da dc oa oc
 exact ⟨p,da,dc,oa,oc,fun r hr=>(hd r hr).1,ho,hl,hm,hb⟩

include P in
theorem rowInterval3531(count da dc q oa oc r j:A.α)
 (ho:Offsets3523 A P da dc q count oa oc)
 (hr:ltP A r count)(hj:ltP A j (rowLen3523 A P q (beta E da dc r))):
 OffInterval3531 A P oa oc (A.add (beta E oa oc r) j) r:=by
 refine ⟨add_ge_left A _ _,?_⟩
 rw [ho.2 r hr]
 exact add_lt_mono_left A C _ _ _ hj

-- A single row's entire physically read payload, with actual reverse
-- numeric addressing. No other row can supply or hide one of its bits.
include P in
theorem wholeRowBit3531(count q b e da dc oa oc r j idx:A.α)
 (ho:Offsets3523 A P da dc q count oa oc)
 (hr:ltP A r count)(hj:ltP A j (rowLen3523 A P q (beta E da dc r)))
 (he:A.add (A.add (beta E oa oc r) j) (A.succ idx)=beta E oa oc count):
 WholeBit3531 A P (beta E oa oc count) count q b e da dc oa oc idx↔
 RowBit3523 A P j (beta E da dc r) q b e r (unaryDest3531 A q (beta E da dc r)):=by
 constructor
 · rintro ⟨s,hs,k,hk,he',hb⟩
   have haddr:A.add (beta E oa oc s) k=A.add (beta E oa oc r) j:=by
     apply add_cancel_left A C _ _ (A.succ idx)
     rw [add_comm A C (A.succ idx) (A.add (beta E oa oc s) k),add_comm A C (A.succ idx) (A.add (beta E oa oc r) j),he',he]
   have hI:=rowInterval3531 A P count da dc q oa oc r j ho hr hj
   have hK:=rowInterval3531 A P count da dc q oa oc s k ho hs hk
   rw [haddr] at hK
   have hsr:=offsetsUniqueInterval3531 A P count da dc q oa oc _ s r ho hs hr hK hI
   subst s
   have hkj:=add_cancel_left A C _ _ _ haddr
   subst k;exact hb
 · intro hb;exact ⟨r,hr,j,hj,he,hb⟩

include P in
theorem expandedRowAddress3531(count da dc q oa oc r j:A.α)
 (ho:Offsets3523 A P da dc q count oa oc)
 (hr:ltP A r count)(hj:ltP A j (rowLen3523 A P q (beta E da dc r))):
 ∃idx,ltP A idx (beta E oa oc count)∧
   A.add (A.add (beta E oa oc r) j) (A.succ idx)=beta E oa oc count:=by
 have hI:=rowInterval3531 A P count da dc q oa oc r j ho hr hj
 have hm:=offsetsMono3531 A P count da dc q oa oc ho (A.succ r) count ((succ_le_lt A C _ _).mpr hr) (le_refl A C _)
 obtain ⟨idx,he⟩:=lt_le_trans A C _ _ _ hI.2 hm
 have hx:leP A (A.succ idx) (beta E oa oc count):=by rw [←he];exact add_ge_right A C _ _
 exact ⟨idx,(succ_le_lt A C _ _).mp hx,he⟩

-- Every payload address has exactly one actual source row and its
-- local bit address, including boundaries in nonstandard models.
include P in
theorem expandedAddressCover3531(count da dc q oa oc x:A.α)
 (ho:Offsets3523 A P da dc q count oa oc)
 (hx:ltP A x (beta E oa oc count)):
 ∃r j,ltP A r count∧ltP A j (rowLen3523 A P q (beta E da dc r))∧
   A.add (beta E oa oc r) j=x :=by
 obtain ⟨r,hr,hI⟩:=offsetsCover3531 A P count da dc q oa oc ho x hx
 obtain ⟨j,hj⟩:=hI.1
 have hlt:=hI.2
 rw [←hj,ho.2 r hr] at hlt
 exact ⟨r,j,hr,add_lt_cancel_left A C _ _ _ hlt,hj⟩

-- Exact whole expansion: positive fixed numerical index p and fixed
-- physical expansion size bound independently of any input F.
include P in
theorem expandedLength3531(q b e R p:A.α)(hp:Expanded3531 A P q b e R p):
 p≠A.zero∧leP A ((M).length p)
  (A.succ (A.mul (A.mul q (num M 36)) (A.add (num M 16) (A.mul (num M 2) q)))):=by
 obtain ⟨da,dc,oa,oc,hd,ho,hl,hm,hb⟩:=hp
 refine ⟨?_,?_⟩
 · intro he
   have hlen:(M).length A.zero=A.zero:=
     ((actualWordGraphs E (expanded_base A C) (expanded_beta A C) (expanded_induction A C) (expanded_half A C) (expanded_length_laws A C)).len_exact _ _ |>.mp (Or.inl ⟨rfl,rfl⟩)).symm
   rw [he,hlen] at hl
   exact (C).noZero _ hl.symm
 · rw [hl]
   obtain ⟨w,hw⟩:=offsetBound3523 A P (A.mul q (num M 36)) da dc q oa oc ho
   exact ⟨w,by rw [succ_add A C,hw]⟩

#print axioms actualExpanded3531
#print axioms rowInterval3531
#print axioms wholeRowBit3531
#print axioms expandedRowAddress3531
#print axioms expandedAddressCover3531
#print axioms expandedLength3531
end ATG.PAResearch.Z3531
