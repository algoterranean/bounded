import CapRow3402
namespace ATG.PAResearch.L3402
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 4

def StdFirstCap3402(raw:List Bool)(q b:Nat):Prop:=
  StdCapRow3402 raw q b 8 2 10 2 0∧
  StdCapRow3402 raw q b 10 1 12 0 2∧
  StdCapRow3402 raw q b 12 2 14 2 1

def capState3402(k:Nat):Nat:=8+2*k
def capHead3402(k:Nat):Nat:=if k=1 then 1 else 2
def capRead3402(k:Nat):Nat:=if k=1 then 1 else 2
def capWrite3402(k:Nat):Nat:=if k=1 then 0 else 2
def capMove3402(k:Nat):Nat:=if k=0 then 0 else if k=1 then 2 else 1
noncomputable def capCell3402(k:Nat)(p:A.α):A.α:=by
  classical
  exact if k≥2∧p=num M 1 then A.zero else initCell3370 A P 3 J p

theorem capReadExact3402(k:Nat)(hk:k<3):
    capCell3402 A P k (num M (capHead3402 k))=num M (capRead3402 k):=by
  classical
  interval_cases k <;> simp [capCell3402,capHead3402,capRead3402,initCell3370,numEq3370 A P]
theorem capMoveExact3402(k:Nat)(hk:k<3):
    moveI M (num M (capHead3402 k)) (num M (capHead3402 (k+1))) (num M (capMove3402 k)):=by
  interval_cases k <;> simp [capHead3402,capMove3402,moveI,oneNum3370 A P,scNum3370 A P,numEq3370 A P,show num M 0=(M).zero from rfl]
theorem capWriteExact3402(k:Nat)(hk:k<3)(p:A.α):
    (p=num M (capHead3402 k)→capCell3402 A P (k+1) p=num M (capWrite3402 k))∧
    (p≠num M (capHead3402 k)→capCell3402 A P (k+1) p=capCell3402 A P k p):=by
  classical
  interval_cases k <;>
    by_cases h0:p=num M 0 <;> by_cases h1:p=num M 1 <;> by_cases h2:p=num M 2
  all_goals try {subst p;simp_all [capCell3402,capHead3402,capWrite3402,initCell3370,numEq3370 A P]}
  all_goals simp_all [capCell3402,capHead3402,capWrite3402,initCell3370,numEq3370 A P,show num M 0=A.zero from rfl]

def CapFrame3402(k:Nat)(q b n T row W:A.α):Prop:=
    (M).bit (stateAtI M q b n T row (num M (capState3402 k))) W∧
    (M).bit (inputAtI M q b n T row (sc M n)) W∧
    (M).bit (headAtI M q b n T row J (num M (capHead3402 k))) W∧
    leP A (num M (capHead3402 k)) T∧
    ∀p,leP A p T→pairAtI M W (cellAtI M q b n T row J p) (capCell3402 A P k p)

include P in
theorem firstCapAdvance3402(raw:List Bool)(q b k:Nat)(hq:14≤q)(hk:k<3)
    (n T i W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(hTable:StdFirstCap3402 raw q b)
    (hFrame:CapFrame3402 A P k (num M q) (num M b) n T i W):
    CapFrame3402 A P (k+1) (num M q) (num M b) n T (sc M i) W:=by
  obtain ⟨hs,hin,hh,hb,hCells⟩:=hFrame
  have hRead:=hCells (num M (capHead3402 k)) hb
  rw [capReadExact3402 A P k hk] at hRead
  have ht:StdCapRow3402 raw q b (capState3402 k) (capRead3402 k) (capState3402 (k+1)) (capWrite3402 k) (capMove3402 k):=by
    interval_cases k
    · exact hTable.1
    · exact hTable.2.1
    · exact hTable.2.2
  obtain ⟨hState,hInput,hHead,hBound,hWrite,hKeep⟩:=capStep3402 A P raw q b
    (capState3402 k) (capRead3402 k) (capState3402 (k+1)) (capWrite3402 k) (capMove3402 k)
    (by unfold capState3402;omega) (by unfold capState3402;omega)
    n T i (num M (capHead3402 k)) (num M (capHead3402 (k+1))) W F
    hTrace hi hb hs hin hh hRead ht (capMoveExact3402 A P k hk)
  refine ⟨hState,hInput,hHead,hBound,fun p hp=>?_⟩
  by_cases he:p=num M (capHead3402 k)
  · rw [(capWriteExact3402 A P k hk p).1 he]
    subst p;exact hWrite
  · rw [(capWriteExact3402 A P k hk p).2 he]
    have hk:=hKeep p hp he
    exact (pairTransport3245 A P W W _ _ _ hk.1 hk.2).mp (hCells p hp)

include P in
theorem firstCapThree3402(raw:List Bool)(q b:Nat)(hq:14≤q)
    (n T i W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (ht:ltP A (sc M (sc M i)) T)(hTable:StdFirstCap3402 raw q b)
    (hBase:CapFrame3402 A P 0 (num M q) (num M b) n T i W):
    CapFrame3402 A P 3 (num M q) (num M b) n T (sc M (sc M (sc M i))) W:=by
  have h12:ltP A (sc M i) (sc M (sc M i)):=by rw [scEq3005 A P (sc M i)];exact lt_self_succ A C _
  have h01:ltP A i (sc M i):=by rw [scEq3005 A P];exact lt_self_succ A C _
  have h1:=firstCapAdvance3402 A P raw q b 0 hq (by decide) n T i W F hTrace
    (lt_le_trans A C _ _ _ h01 (le_trans A C _ _ _ (lt_le A _ _ h12) (lt_le A _ _ ht))) hTable hBase
  have h2:=firstCapAdvance3402 A P raw q b 1 hq (by decide) n T (sc M i) W F hTrace
    (lt_le_trans A C _ _ _ h12 (lt_le A _ _ ht)) hTable h1
  exact firstCapAdvance3402 A P raw q b 2 hq (by decide) n T (sc M (sc M i)) W F hTrace ht hTable h2

#print axioms capReadExact3402
#print axioms capMoveExact3402
#print axioms capWriteExact3402
#print axioms firstCapAdvance3402
#print axioms firstCapThree3402
end ATG.PAResearch.L3402
