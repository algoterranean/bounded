import TokenSyntax3417
namespace ATG.PAResearch.A3417
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3417 ATG.PAResearch.A3409 ATG.PAResearch.A3401
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def sc3(t:A.α):A.α:=A.succ (A.succ (A.succ t))
include P in
theorem sc3Exact(t:A.α):sc M (sc M (sc M t))=sc3 A t:=by simp [sc3,scEq3005 A P]

include P in
theorem budgetAdd(m:A.α):tokenBudget A m=A.add m (num M 4):=by
  unfold tokenBudget
  rw [numSucc2973 A P 3,numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0]
  change _=A.add m (A.succ (A.succ (A.succ (A.succ A.zero))))
  simp only [(C).addS,(C).add0]

include P in
theorem paidSucc(k B:A.α):paidRow A (A.succ k) B=A.add (paidRow A k B) B:=by
  unfold paidRow
  rw [succ_mul A C,succ_add A C]

include P in
theorem succMono(x y:A.α)(hx:leP A x y):leP A (A.succ x) (A.succ y):=by
  obtain ⟨z,hz⟩:=hx
  exact ⟨z,by rw [succ_add A C,hz]⟩

include P in
theorem paidMono(k l B:A.α)(hk:leP A k l):leP A (paidRow A k B) (paidRow A l B):=by
  unfold paidRow
  apply succMono A P
  have h:=mul_mono_left A C _ _ B hk
  rwa [mul_comm A C B k,mul_comm A C B l] at h

include P in
theorem budgetMono(k l:A.α)(hk:leP A k l):leP A (tokenBudget A k) (tokenBudget A l):=by
  rw [budgetAdd A P,budgetAdd A P]
  rw [add_comm A C k _,add_comm A C l _]
  exact add_mono_left A C _ _ _ hk

include P in
theorem elapsedOtherEq(t run:A.α):A.succ (A.add (sc3 A t) run)=A.add t (tokenBudget A run):=by
  unfold sc3 tokenBudget
  simp only [succ_add A C,(C).addS]

include P in
theorem strokeLeOther(t r:A.α):leP A (sc3 A t) (A.succ (A.add (sc3 A t) r)):=
  le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))

-- Paid per-token upper budget m+4. Every actual third/rewind step
-- is strictly inside the common internal horizon.
include P in
theorem elapsedPay(t run mx k m T:A.α)(ht:leP A t (paidRow A k (tokenBudget A m)))
    (hr:leP A run mx)(hmx:leP A mx k)(hk:ltP A k m)
    (hT:leP A (paidRow A (A.succ m) (tokenBudget A m)) T):
    leP A (sc3 A t) (paidRow A (A.succ k) (tokenBudget A m))∧
    leP A (A.succ (A.add (sc3 A t) run)) (paidRow A (A.succ k) (tokenBudget A m))∧
    ltP A (A.add (sc3 A t) run) T∧ltP A t T∧ltP A (A.succ t) T∧ltP A (A.succ (A.succ t)) T:=by
  have hrm:leP A run m:=le_trans A C _ _ _ hr (le_trans A C _ _ _ hmx (lt_le A _ _ hk))
  have hOther:leP A (A.succ (A.add (sc3 A t) run)) (paidRow A (A.succ k) (tokenBudget A m)):=by
    rw [elapsedOtherEq A P,paidSucc A P]
    apply le_trans A C _ (A.add t (tokenBudget A m)) _
    · exact add_mono_left A C _ _ t (budgetMono A P _ _ hrm)
    · rw [add_comm A C t _,add_comm A C (paidRow A k (tokenBudget A m)) _]
      exact add_mono_left A C _ _ _ ht
  have hpaid:leP A (paidRow A (A.succ k) (tokenBudget A m)) T:=
    le_trans A C _ _ _ (paidMono A P _ _ _ (succMono A P _ _ (lt_le A _ _ hk))) hT
  have hR:ltP A (A.add (sc3 A t) run) T:=(succ_le_lt A C _ _).mp (le_trans A C _ _ _ hOther hpaid)
  have h3:ltP A (sc3 A t) T:=le_lt_trans A C _ _ _ (add_ge_left A _ _) hR
  have h2:ltP A (A.succ (A.succ t)) T:=lt_trans A C _ _ _ (lt_self_succ A C _) h3
  have h1:=lt_trans A C _ _ _ (lt_self_succ A C (A.succ t)) h2
  have h0:=lt_trans A C _ _ _ (lt_self_succ A C t) h1
  exact ⟨le_trans A C _ _ _ (strokeLeOther A P _ _) hOther,hOther,hR,h0,h1,h2⟩

include P in
theorem tokenPosNext(k:A.α):tokenPos A P (A.succ k)=sc3 A (tokenPos A P k):=by
  unfold tokenPos sc3
  rw [succ_mul A C]
  have h3:num M 3=A.succ (A.succ (A.succ A.zero)):=by rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0];rfl
  rw [h3]
  simp only [(C).addS,(C).add0]

include P in
theorem tokenInputPay(k m n:A.α)(hk:ltP A k m)(hn:n=A.mul m (num M 3)):
    ltP A (tokenPos A P k) (A.succ n)∧ltP A (A.succ (tokenPos A P k)) (A.succ n)∧
      ltP A (A.succ (A.succ (tokenPos A P k))) (A.succ n):=by
  have hm:=mul_mono_left A C _ _ (num M 3) ((succ_le_lt A C _ _).mpr hk)
  rw [mul_comm A C (num M 3) _,mul_comm A C (num M 3) m,←hn] at hm
  have h:= (lt_succ_le A C _ _).mpr hm
  have he:A.mul (A.succ k) (num M 3)=A.succ (A.succ (tokenPos A P k)):=by
    unfold tokenPos
    rw [succ_mul A C]
    have h3:num M 3=A.succ (A.succ (A.succ A.zero)):=by rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0];rfl
    rw [h3]
    simp only [(C).addS,(C).add0]
  rw [he] at h
  have h1:=lt_trans A C _ _ _ (lt_self_succ A C (A.succ (tokenPos A P k))) h
  have h0:=lt_trans A C _ _ _ (lt_self_succ A C (tokenPos A P k)) h1
  exact ⟨h0,h1,h⟩

-- Every actual internal interior scanner position has a genuine data
-- symbol, not left/right boundary. The raw input bit is read from F.
include P in
theorem innerSymbol(n ip F:A.α)(hp:ltP A A.zero ip)(hi:ltP A ip (sc M n)):
    ∃a:Nat,1≤a∧a≤2∧inputSymbolI M n ip (num M a) F:=by
  have hne:ip≠A.zero:=by intro h;rw [h] at hp;exact lt_irrefl A C _ hp
  obtain ⟨j,hj⟩:=(zero_or_succ A C ip).resolve_left hne
  rw [hj,scEq3005 A P] at hi
  have hjn:ltP A j n:=(succ_le_lt A C _ _).mp ((lt_succ_le A C _ _).mp hi)
  by_cases hbit:(M).bit j F
  · exact ⟨2,by decide,by decide,Or.inr (Or.inr ⟨j,lt_le A _ _ hjn,(strictPA3085 A P _ _).mpr hjn,hj.trans (scEq3005 A P j).symm,Or.inr ⟨hbit,rfl⟩⟩)⟩
  · exact ⟨1,by decide,by decide,Or.inr (Or.inr ⟨j,lt_le A _ _ hjn,(strictPA3085 A P _ _).mpr hjn,hj.trans (scEq3005 A P j).symm,Or.inl ⟨hbit,zero_add A C _⟩⟩)⟩

#print axioms sc3Exact
#print axioms budgetAdd
#print axioms paidSucc
#print axioms succMono
#print axioms paidMono
#print axioms budgetMono
#print axioms elapsedOtherEq
#print axioms strokeLeOther
#print axioms elapsedPay
#print axioms tokenPosNext
#print axioms tokenInputPay
#print axioms innerSymbol
end ATG.PAResearch.A3417
