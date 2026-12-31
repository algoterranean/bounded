import Echo3409
import WidthMeta3401
import ReadScan3237
namespace ATG.PAResearch.A3409
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

structure WidthCtx(ρ:A.Env)(q b n T e W F:A.α):Prop where
  hQ:ρ 0=q
  hb:ρ 1=b
  hWidth:b=(M).length (A.succ q)
  hq:leP A (num M 67) q
  hBits:RowBits A P wrappedRowsD ρ q b e
  hR:RankLocal3229 A P q b W
  hBody:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search)

noncomputable def scanH(h j:A.α):A.α:=if j=A.zero then A.zero else h
noncomputable def scanV(mx j p:A.α):A.α:=if j=A.zero then A.zero else widthCell A P mx p

def WidthFrame(q b n T row s ip h mx W:A.α):Prop:=
  SFrame A P q b n T row s ip W (scanH A h) (scanV A P mx)∧
    (M).bit (sOutLen M q b n T row A.zero) W

theorem scanHReplace(h h':A.α):replaceHead A (scanH A h) h'=scanH A h':=by
  funext j;unfold replaceHead scanH;split_ifs <;> rfl

include P in
theorem nOneNe:num M 1≠A.zero:=by intro h;have hh:=numInj2981 A P (show num M 1=num M 0 from h);omega

include P in
theorem scanHOne(h:A.α):scanH A h (num M 1)=h:=by simp [scanH,nOneNe A P]

include P in
theorem scanWorkZero(h mx:A.α):scanV A P mx (num M 0) (scanH A h (num M 0))=num M 0:=by simp [scanV,show num M 0=A.zero by rfl]

include P in
theorem scanWorkOne(h mx:A.α):scanV A P mx (num M 1) (scanH A h (num M 1))=widthCell A P mx h:=by simp [scanV,scanH,nOneNe A P]

include P in
theorem widthCellOne(h mx:A.α)(hp:ltP A A.zero h)(hm:leP A h mx):widthCell A P mx h=num M 1:=by
  have hne:h≠A.zero:=by intro he;rw [he] at hp;exact lt_irrefl A C _ hp
  simp [widthCell,hne,hm]

include P in
theorem inpTotalNat(n ip F:A.α)(hip:leP A ip (sc M n)):
    ∃a:Nat,a<4∧inputSymbolI M n ip (num M a) F:=by
  rw [scEq3005 A P] at hip
  obtain ⟨a,ha,hh⟩:=inputSymbolTotal3237 A P n ip F hip
  obtain ⟨i,hi,he⟩:=finiteIndex2973 A P a 3 ha
  rw [he] at hh
  exact ⟨i,by omega,hh⟩

include P in
theorem canonicalEcho(ρ:A.Env)(q b n T i e W F ip ip' h h' mx:A.α)
    (s a v d im mv:Nat)(ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
    (hs:s<67)(ha:a<4)(hv:v<3)(hd:d<68)(hTable:EchoTable s a 0 v d im mv)
    (hFrame:WidthFrame A P q b n T i (num M s) ip h mx W)(hIp:leP A ip (sc M n))
    (hInput:inputSymbolI M n ip (num M a) F)
    (hRead:widthCell A P mx h=num M v)
    (hIMove:inputMoveI M ip ip' (num M im) (sc M n))
    (hMove:moveI M h h' (num M mv)):
    WidthFrame A P q b n T (sc M i) (num M d) ip' h' mx W:=by
  have hh:=echoStep A P ρ q b n T i e W F ip ip' A.zero h' s a 0 v d im mv (scanH A h) (scanV A P mx)
    ctx.hQ ctx.hb ctx.hWidth ctx.hq ctx.hBits ctx.hR ctx.hBody ht hs ha (by decide) hv hd hTable
    hFrame.1 hIp hInput (scanWorkZero A P h mx) ((scanWorkOne A P h mx).trans hRead) hIMove
    (by rw [scanHOne A P];exact hMove) (zero_le A C _) hFrame.2
  rw [scanHReplace A h h'] at hh
  exact hh

include P in
theorem canonicalBackLeft(ρ:A.Env)(q b n T i e W F ip p mx:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hip:leP A ip (sc M n))
    (hm:leP A (A.succ p) mx)
    (h:WidthFrame A P q b n T i (num M 8) ip (A.succ p) mx W):
    WidthFrame A P q b n T (sc M i) (num M 8) ip p mx W:=by
  obtain ⟨a,ha,hsym⟩:=inpTotalNat A P n ip F hip
  have htab:EchoTable 8 a 0 1 8 1 0:=backTable a 0 1 ha (by decide) (by decide)
  apply canonicalEcho A P ρ q b n T i e W F ip ip (A.succ p) p mx 8 a 1 8 1 0 ctx ht (by decide) ha (by decide) (by decide) htab h hip hsym
  · exact widthCellOne A P _ _ (succ_pos A C _) hm
  · exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · exact Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩

include P in
theorem canonicalBackMarker(ρ:A.Env)(q b n T i e W F ip mx:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hip:leP A ip (sc M n))
    (h:WidthFrame A P q b n T i (num M 8) ip A.zero mx W):
    WidthFrame A P q b n T (sc M i) (num M 1) ip (A.succ A.zero) mx W:=by
  obtain ⟨a,ha,hsym⟩:=inpTotalNat A P n ip F hip
  have htab:EchoTable 8 a 0 2 1 1 2:=backTable a 0 2 ha (by decide) (by decide)
  apply canonicalEcho A P ρ q b n T i e W F ip ip A.zero (A.succ A.zero) mx 8 a 2 1 1 2 ctx ht (by decide) ha (by decide) (by decide) htab h hip hsym
  · simp [widthCell]
  · exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)

include P in
theorem canonicalEndRight(ρ:A.Env)(q b n T i e W F ip h mx:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hip:leP A ip (sc M n))
    (hp:ltP A A.zero h)(hm:leP A h mx)
    (hf:WidthFrame A P q b n T i (num M 9) ip h mx W):
    WidthFrame A P q b n T (sc M i) (num M 9) ip (A.succ h) mx W:=by
  obtain ⟨a,ha,hsym⟩:=inpTotalNat A P n ip F hip
  apply canonicalEcho A P ρ q b n T i e W F ip ip h (A.succ h) mx 9 a 1 9 1 2 ctx ht (by decide) ha (by decide) (by decide) (endScanTable a 0 ha (by decide)) hf hip hsym
  · exact widthCellOne A P _ _ hp hm
  · exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)

#print axioms scanHReplace
#print axioms scanHOne
#print axioms scanWorkZero
#print axioms scanWorkOne
#print axioms widthCellOne
#print axioms inpTotalNat
#print axioms canonicalEcho
#print axioms canonicalBackLeft
#print axioms canonicalBackMarker
#print axioms canonicalEndRight
end ATG.PAResearch.A3409
