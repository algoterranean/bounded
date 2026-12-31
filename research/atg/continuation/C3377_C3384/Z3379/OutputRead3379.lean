import SearchOutput3379
import AllPrefix3339
import RawTokenD3101
namespace ATG.PAResearch.Z3379
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3339
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open Arithmetic (feval teval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P

-- Exact arithmetic term for the physical output bit address of search
-- rows, carrying both output length and payload lanes.
def sHeadT(q n:PATerm):PATerm:=.add (.add q (nTerm3101 2)) (.add n (nTerm3101 2))
def sCellT(q n T:PATerm):PATerm:=.add (sHeadT q n) (.mul (nTerm3101 2) (.add T (nTerm3101 1)))
def sOutT(q n T:PATerm):PATerm:=.add (sCellT q n T) (.mul (nTerm3101 4) (.add T (nTerm3101 1)))
def sSizeT(q n T:PATerm):PATerm:=.add (sOutT q n T) (.mul (nTerm3101 2) (.add T (nTerm3101 1)))
def sRowT(q b n T i:PATerm):PATerm:=.add (.mul (.add q (nTerm3101 2)) b) (.mul i (sSizeT q n T))
def sBitT(q b n T i j:PATerm):PATerm:=
  .add (sRowT q b n T i) (.add (sOutT q n T) (.add (.add T (nTerm3101 1)) j))

include P in
theorem sBitT_exact(ρ:A.Env)(q b n T i j:PATerm):
    teval E ρ (sBitT q b n T i j)=sOutBit M (teval E ρ q) (teval E ρ b)
      (teval E ρ n) (teval E ρ T) (teval E ρ i) (teval E ρ j):=by
  simp only [sBitT,sRowT,sSizeT,sOutT,sCellT,sHeadT,Arithmetic.teval,nTermEval3101 A P]
  unfold sOutBit sRowBase sRowSize sOutBase sCellBase sHeadBase sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

def sPayloadD:DFormula:=bitD (.var 6) (sBitT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 0))
def sPayloadEnv(q b n T row W:A.α):A.Env
  | 0=>q | 1=>b | 2=>n | 3=>T | 4=>row | _=>W

include P in
theorem sPayloadD_exact(q b n T row W j:A.α):
    feval E (Arithmetic.push j (sPayloadEnv A q b n T row W)) sPayloadD↔
      (M).bit (sOutBit M q b n T row j) W:=by
  unfold sPayloadD
  rw [bitD_internal E H Q,sBitT_exact A P]
  rfl

include P in
theorem readPhysicalPayload(q b n T row W l:A.α):
    ∃v,(M).length v=A.succ l∧(M).bit l v∧
      ∀j,ltP A j l→((M).bit j v↔(M).bit (sOutBit M q b n T row j) W):=by
  obtain ⟨v,hlen,hbits,hmark⟩:=actual_marked_comprehension A P sPayloadD l (sPayloadEnv A q b n T row W)
  exact ⟨v,hlen,hmark,fun j hj=>(hbits j hj).trans (sPayloadD_exact A P q b n T row W j)⟩

/- Transfer actual historical nonempty raw Val to a marked word
    agreeing at all variables of the original exact max-name. -/
include P in
theorem rawVal_sameWidth(F N cap a v:A.α)
    (hF:@RawHead3331 M F N)(hn:ltP A A.zero N)
    (hmax:MaxName3331 (GlobalRawCode M F N) cap)
    (ha:Check A P rawCheckD (rawEnv A F a))
    (hvlen:(M).length v=A.succ (A.succ cap))(hvmark:(M).bit (A.succ cap) v)
    (hag:Agree3339 A P a v (A.succ cap)):
    Check A P rawCheckD (rawEnv A F v):=by
  obtain ⟨hflen,hfmark,hg,c,halen,hamark,hupper,hocc,hhit⟩:=
    (rawCheck_iff_global3339 A P F a N hF hn).mp ha
  have hc:MaxName3331 (GlobalRawCode M F N) c:=
    ⟨fun j ⟨start,len,i,p,hcl,hl⟩=>hupper start len hcl i j p hl,hocc⟩
  have he:c=cap:=maxName_unique3331 (basic_facts M (literalPAV03205 A P) (fun _=>A.zero))
    (literalPAV03205 A P) (fun _=>A.zero) _ _ _ hc hmax
  subst c
  apply (rawCheck_iff_global3339 A P F v N hF hn).mpr
  refine ⟨hflen,hfmark,hg,cap,?_,?_,hupper,hocc,?_⟩
  · simpa [actual_suc A P] using hvlen
  · simpa [actual_suc A P] using hvmark
  · intro start len hcl
    obtain ⟨i,j,p,hl,hh⟩:=hhit start len hcl
    have hj:leP A j cap:=hupper start len hcl i j p hl
    have hj':ltP A j (A.succ cap):=(lt_succ_le A C _ _).mpr hj
    exact ⟨i,j,p,hl,(hag j hj').symm.trans hh⟩

/- Actual physical final output payload: supplied row bits agree with
    the successful full-width query prefix, so the SAME output word
    (not a different existential witness) passes historical Val. -/
include P in
theorem finalPayloadVal(F N cap p child q b n T row W:A.α)
    (hF:@RawHead3331 M F N)(hn:ltP A A.zero N)
    (hmax:MaxName3331 (GlobalRawCode M F N) cap)
    (hprefix:PrefixVal3339 A P child F p (A.succ cap))
    (hchild:NumericSat A P child)
    (hmatch:∀j,ltP A j (A.succ cap)→
      ((M).bit (sOutBit M q b n T row j) W↔(M).bit j p)):
    ∃v,(M).length v=A.succ (A.succ cap)∧(M).bit (A.succ cap) v∧
      (∀j,ltP A j (A.succ cap)→
        ((M).bit j v↔(M).bit (sOutBit M q b n T row j) W))∧
      Check A P rawCheckD (rawEnv A F v):=by
  obtain ⟨a,ha⟩:=hchild
  obtain ⟨hbase,hagree⟩:=(hprefix a).mp ha
  obtain ⟨v,hvlen,hvmark,hvbits⟩:=readPhysicalPayload A P q b n T row W (A.succ cap)
  refine ⟨v,hvlen,hvmark,hvbits,rawVal_sameWidth A P F N cap a v hF hn hmax hbase hvlen hvmark ?_⟩
  intro j hj
  exact (hagree j hj).trans ((hvbits j hj).trans (hmatch j hj)).symm

#print axioms sBitT_exact
#print axioms sPayloadD_exact
#print axioms readPhysicalPayload
#print axioms rawVal_sameWidth
#print axioms finalPayloadVal
end ATG.PAResearch.Z3379
