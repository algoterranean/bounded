import StaticStep3401
import WidthTable3401
namespace ATG.PAResearch.A3401
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

theorem prefixTable(s a w v:Nat)(hs:0<s)(hs':s<4)(ha:1≤a)(ha':a≤2)(hw:w<3)(hv:v<3):
    staticTag (scanN s a w v)=2*s+(a-1)∧
    staticAction (scanN s a w v) 0=w∧staticAction (scanN s a w v) 1=v∧
    staticAction (scanN s a w v) 2=2∧staticAction (scanN s a w v) 3=1∧
    staticAction (scanN s a w v) 4=1∧staticAction (scanN s a w v) 5=0:=by
  have ht:=widthTableExact ⟨s,by omega⟩ ⟨a,by omega⟩ ⟨w,hw⟩ ⟨v,hv⟩ hs
  have hs8:s≠8:=by omega
  have hs9:s≠9:=by omega
  have ha0:a≠0:=by omega
  have ha3:a≠3:=by omega
  simp [widthTag,widthActs,widthOrdinal,hs8,hs9,ha0,ha3,hs'] at ht
  exact ⟨ht.1,ht.2 0,ht.2 1,ht.2 2,ht.2 3,ht.2 4,ht.2 5⟩

include P in
theorem widthPrefixStep(ρ:A.Env)(q b n T i e W F ip k:A.α)
    (s a w v:Nat)(H:A.α→A.α)(V:A.α→A.α→A.α)
    (hQ:ρ 0=q)(hb:ρ 1=b)(hWidth:b=(M).length (A.succ q))(hq:leP A (num M 67) q)
    (hBits:RowBits A P wrappedRowsD ρ q b e)(hR:RankLocal3229 A P q b W)
    (hBody:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
    (ht:ltP A i T)(hs:0<s)(hs':s<4)(ha:1≤a)(ha':a≤2)(hw:w<3)(hv:v<3)
    (hFrame:SFrame A P q b n T i (num M s) ip W H V)(hIp:ltP A ip (sc M n))
    (hInput:inputSymbolI M n ip (num M a) F)
    (hW:V (num M 0) (H (num M 0))=num M w)(hV:V (num M 1) (H (num M 1))=num M v)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M q b n T i k) W):
    SFrame A P q b n T (sc M i) (num M (2*s+(a-1))) (sc M ip) W H V∧
      (M).bit (sOutLen M q b n T (sc M i) k) W:=by
  obtain ⟨hd,h0,h1,h2,h3,h4,h5⟩:=prefixTable s a w v hs hs' ha ha' hw hv
  have hm:inputMoveI M ip (sc M ip) (num M (staticAction (scanN s a w v) 2)) (sc M n):=by
    rw [h2]
    exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr hIp,rfl⟩⟩)
  have hHead:∀j,ltP A j (num M 2)→moveI M (H j) (H j) (rowMv A P (scanN s a w v) j):=by
    intro j hj
    unfold rowMv
    rw [h3,h4]
    simp only [ite_self]
    exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hNew:∀j p,ltP A j (num M 2)→leP A p T→
      (p=H j→V j p=rowWr A P (scanN s a w v) j)∧(p≠H j→V j p=V j p):=by
    intro j p hj hp
    refine ⟨fun he=>?_,fun _=>rfl⟩
    rw [he]
    rcases finiteTape A P j hj with he0|he1
    · subst j;simpa [rowWr,h0] using hW
    · subst j
      have hn:num M 1≠A.zero:=by intro hh;have hh':=numInj2981 A P (show num M 1=num M 0 from hh);omega
      simpa [rowWr,hn,h1] using hV
  have hh:=staticSilentStep A P ρ q b n T i e W F ip (sc M ip) k s a w v H H V V
    hQ hb hWidth hq hBits hR hBody ht (by omega) (by omega) hw hv hFrame (lt_le A _ _ hIp)
    hInput hW hV hm hHead hNew h5 hk hOut
  unfold staticDestV at hh
  rw [hd,if_pos (by omega : 2*s+(a-1)<68)] at hh
  exact hh

#print axioms prefixTable
#print axioms widthPrefixStep
end ATG.PAResearch.A3401
