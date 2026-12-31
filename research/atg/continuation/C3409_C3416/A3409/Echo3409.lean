import WidthStroke3401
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

def EchoTable(s a w v d im mv:Nat):Prop:=
    staticTag (scanN s a w v)=d∧staticAction (scanN s a w v) 0=w∧staticAction (scanN s a w v) 1=v∧
    staticAction (scanN s a w v) 2=im∧staticAction (scanN s a w v) 3=1∧
    staticAction (scanN s a w v) 4=mv∧staticAction (scanN s a w v) 5=0

theorem thirdOtherTable(s a w v:Nat)(hs:4≤s)(hs':s<8)(ha:1≤a)(ha':a≤2)(hw:w<3)(hv:v<3)
    (hNot:2*(s-4)+(a-1)≠4):EchoTable s a w v 8 2 0:=by
  have ht:=widthTableExact ⟨s,by omega⟩ ⟨a,by omega⟩ ⟨w,hw⟩ ⟨v,hv⟩  (show 0<s from by omega)
  have hs8:s≠8:=by omega
  have hs9:s≠9:=by omega
  have hs4:¬s<4:=by omega
  have ha0:a≠0:=by omega
  have ha3:a≠3:=by omega
  simp [widthTag,widthActs,widthOrdinal,hs8,hs9,hs4,ha0,ha3,hNot] at ht
  exact ⟨ht.1,ht.2 0,ht.2 1,ht.2 2,ht.2 3,ht.2 4,ht.2 5⟩

theorem backTable(a w v:Nat)(ha:a<4)(hw:w<3)(hv:v<3):EchoTable 8 a w v (if v=2 then 1 else 8) 1 (if v=2 then 2 else 0):=by
  have ht:=widthTableExact ⟨8,by decide⟩ ⟨a,ha⟩ ⟨w,hw⟩ ⟨v,hv⟩ (by decide)
  by_cases h:v=2 <;> simp [widthTag,widthActs,widthOrdinal,h] at ht ⊢ <;>
    exact ⟨ht.1,ht.2 0,ht.2 1,ht.2 2,ht.2 3,ht.2 4,ht.2 5⟩

theorem endScanTable(a w:Nat)(ha:a<4)(hw:w<3):EchoTable 9 a w 1 9 1 2:=by
  have ht:=widthTableExact ⟨9,by decide⟩ ⟨a,ha⟩ ⟨w,hw⟩ ⟨1,by decide⟩ (by decide)
  exact ⟨ht.1,ht.2 0,ht.2 1,ht.2 2,ht.2 3,ht.2 4,ht.2 5⟩

noncomputable def replaceHead(H:A.α→A.α)(h j:A.α):A.α:=if j=A.zero then H j else h

-- Exact original finite echo transition, all work cells unchanged,
-- work0 head stays, work1 moves to the explicitly verified physical h.
include P in
theorem echoStep(ρ:A.Env)(q b n T i e W F ip ip' k h:A.α)
    (s a w v d im mv:Nat)(H:A.α→A.α)(V:A.α→A.α→A.α)
    (hQ:ρ 0=q)(hb:ρ 1=b)(hWidth:b=(M).length (A.succ q))(hq:leP A (num M 67) q)
    (hBits:RowBits A P wrappedRowsD ρ q b e)(hR:RankLocal3229 A P q b W)
    (hBody:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
    (ht:ltP A i T)(hs:s<67)(ha:a<4)(hw:w<3)(hv:v<3)(hd:d<68)
    (hTable:EchoTable s a w v d im mv)
    (hFrame:SFrame A P q b n T i (num M s) ip W H V)(hIp:leP A ip (sc M n))
    (hInput:inputSymbolI M n ip (num M a) F)
    (hW:V (num M 0) (H (num M 0))=num M w)(hV:V (num M 1) (H (num M 1))=num M v)
    (hIMove:inputMoveI M ip ip' (num M im) (sc M n))
    (hMove:moveI M (H (num M 1)) h (num M mv))
    (hk:leP A k T)(hOut:(M).bit (sOutLen M q b n T i k) W):
    SFrame A P q b n T (sc M i) (num M d) ip' W (replaceHead A H h) V∧
      (M).bit (sOutLen M q b n T (sc M i) k) W:=by
  obtain ⟨hDest,h0,h1,h2,h3,h4,h5⟩:=hTable
  have hHead:∀j,ltP A j (num M 2)→moveI M (H j) (replaceHead A H h j) (rowMv A P (scanN s a w v) j):=by
    intro j hj
    unfold replaceHead rowMv
    rw [h3,h4]
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [if_pos rfl];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
    · have hn:num M 1≠A.zero:=by intro hh;have hh':=numInj2981 A P (show num M 1=num M 0 from hh);omega
      simpa [hn] using hMove
  have hNew:∀j p,ltP A j (num M 2)→leP A p T→
      (p=H j→V j p=rowWr A P (scanN s a w v) j)∧(p≠H j→V j p=V j p):=by
    intro j p hj hp
    refine ⟨fun he=>?_,fun _=>rfl⟩
    rw [he]
    rcases finiteTape A P j hj with rfl|rfl
    · simpa [rowWr,h0] using hW
    · have hn:num M 1≠A.zero:=by intro hh;have hh':=numInj2981 A P (show num M 1=num M 0 from hh);omega
      simpa [rowWr,hn,h1] using hV
  have hh:=staticSilentStep A P ρ q b n T i e W F ip ip' k s a w v H (replaceHead A H h) V V
    hQ hb hWidth hq hBits hR hBody ht hs ha hw hv hFrame hIp hInput hW hV
    (by rw [h2];exact hIMove) hHead hNew h5 hk hOut
  unfold staticDestV at hh
  rw [hDest,if_pos hd] at hh
  exact hh

#print axioms thirdOtherTable
#print axioms backTable
#print axioms endScanTable
#print axioms echoStep
end ATG.PAResearch.A3409
