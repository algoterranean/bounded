import SearchBody3379
import OutputAdvance3379
import Scan3378
namespace ATG.PAResearch.Z3387
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3269 ATG.PAResearch.L3362
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def SFrame(q b n T row state ip W:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α):Prop:=
  (M).bit (sStateAt M q b n T row state) W∧
  (M).bit (sInputAt M q b n T row ip) W∧
  ∀j,ltP A j (num M 2)→leP A (H j) T∧
    (M).bit (sHeadAt M q b n T row j (H j)) W∧
    ∀p,leP A p T→pairAtI M W (sCellAt M q b n T row j p) (V j p)

include P in
theorem blankSFrame(q b n T e W F:A.α)
    (hi:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .search 0)):
    SFrame A P q b n T A.zero A.zero A.zero W (fun _=>A.zero) (fun _ _=>A.zero):=by
  have hh: (M).bit (sStateAt M q b n T A.zero A.zero) W∧
    (M).bit (sInputAt M q b n T A.zero A.zero) W∧
    (∀j,leP A j (num M 2)→ltI M j (num M 2)→
      (M).bit (sHeadAt M q b n T A.zero j A.zero) W∧
      ∀p,leP A p T→pairAtI M W (sCellAt M q b n T A.zero j p) A.zero) :=by
    simp [dynInitial,Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
      numeral,evalNumeral,push,dynState,dynIn,dynHead,dynCell,dynOutLen,dynBase,
      dynRowSize,dynRankSize,dynOutBase,dynCellBase,dynHeadBase,dynT,dynB,dynN,dynQ,dynK,tapes,fields,
      sc,sHeadBase,sCellBase,sOutBase,sRowSize,sRowBase,sOutLen,sStateAt,sInputAt,sHeadAt,sCellAt,
      existsN,all,imp,lt,twoBitValue,pairAtI,ltI,and_imp] at hi ⊢
    refine ⟨hi.1,hi.2.1,fun j _ hj hn=>?_⟩
    obtain ⟨hHead,hCells⟩:=hi.2.2.1 j hj hn
    refine ⟨hHead,fun p hp=>?_⟩
    rcases hCells p hp with h|h|h
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine ⟨hh.1,hh.2.1,?_⟩
  intro j hj
  have h:=hh.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
  exact ⟨zero_le A C _,h.1,h.2⟩

include P in
theorem searchReadUnique(q b n T row j x y W:A.α)
    (hs:sShape M q b n T row W)(hj:ltP A j (num M 2))
    (hx:sRead M q b n T row j x W)(hy:sRead M q b n T row j y W):x=y:=by
  obtain ⟨p,hp,hpb,hx⟩:=hx
  obtain ⟨p',hp',hp'b,hy⟩:=hy
  obtain ⟨s,_,_,hh⟩:=(hs.2.2.1 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
  have he:p=p':=((hh p hp).mp hpb).trans ((hh p' hp').mp hp'b).symm
  subst p'
  exact pairUnique3229 A P W _ _ _ hx hy

include P in
theorem searchSelected(q b n T row state ip a u v e W F:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α)
    (hs:ltP A state q)(hShape:sShape M q b n T row W)
    (hStep:sStep M q b n T row e W F)
    (hFrame:SFrame A P q b n T row state ip W H V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip a F)
    (hSc0:V (num M 0) (H (num M 0))=u)
    (hSc1:V (num M 1) (H (num M 1))=v):
    let r:=sScanRow M state a u v
    sNextState M q b n T row r e W∧sNextInput M q b n T row r ip e W∧
      sNextWork M q b n T row r e W∧sNextOut M q b n T row r e W:=by
  obtain ⟨st,hst,hstBit,hLive,_⟩:=hStep
  obtain ⟨st0,_,hstU⟩:=hShape.1
  have hsb:leP A state (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hs) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
  have he:st=state:=((hstU st hst).mp hstBit).trans ((hstU state hsb).mp hFrame.1).symm
  subst st
  obtain ⟨ip0,hip,hib,a0,ha,ha',w0,hw0,w1,hw1,hread,hnext,hni,hwork,hout⟩:=hLive ((strictPA3085 A P _ _).mpr hs)
  obtain ⟨x,hx,hxB⟩:=hShape.2.1
  have he:ip0=ip:=((hxB ip0 hip).mp hib).trans ((hxB ip hIp).mp hFrame.2.1).symm
  subst ip0
  have ha0:a0=a:=inputSymbolUnique3269 A P n ip a0 a F ha' hInput
  subst a0
  have hz(j z:A.α)(hj:ltP A j (num M 2))(hv:V j (H j)=z):sRead M q b n T row j z W:=by
    obtain ⟨hh,hhB,hc⟩:=hFrame.2.2 j hj
    refine ⟨H j,hh,hhB,?_⟩
    rw [←hv];exact hc (H j) hh
  obtain ⟨r0,r1⟩:=hread
  have hj0:=numLt3362 A P 0 2 (by decide)
  have hj1:=numLt3362 A P 1 2 (by decide)
  have h0:=searchReadUnique A P q b n T row _ w0 u W hShape hj0 r0 (hz _ _ hj0 hSc0)
  have h1:=searchReadUnique A P q b n T row _ w1 v W hShape hj1 r1 (hz _ _ hj1 hSc1)
  subst w0;subst w1
  exact ⟨hnext,hni,hwork,hout⟩

include P in
theorem sDestination(q b n T row r e W d:A.α)
    (hR:RankLocal3229 A P q b W)(hd:leP A d (A.succ q))
    (hs:sNextState M q b n T row r e W)
    (hbits:∀j,ltP A j b→
      ((M).bit (A.add (sCodeRow M q b r) j) e↔rankBit3229 A P W b d j)):
    (M).bit (sStateAt M q b n T (sc M row) d) W:=by
  obtain ⟨t,ht,htB,htBits⟩:=hs
  have ht':leP A t (A.succ q):=by rw [←scEq3005 A P];exact ht
  have he:t=d:=rankInject3229 A P W q b hR t d ht' hd
    (fun j hj=>((htBits j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).symm.trans (hbits j hj)))
  exact he ▸ htB

#print axioms blankSFrame
#print axioms searchReadUnique
#print axioms searchSelected
#print axioms sDestination
end ATG.PAResearch.Z3387
