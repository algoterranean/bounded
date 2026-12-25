import PaperIIPCMFairController1065
import PaperIISourceGuardedIteration
/-! Actual bounded native fair schedule: scan at most coordinate length
candidate prefix sizes, record the largest completed size and only
then emit its code. The state consists of an input and two unary
indices, never all the candidate histories or codes. -/
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMFairScan1065
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open SourceGuardedIteration PCMWordCompFull ConePack
open PCMLCCSourceBridge PCMFairController1065
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open StandardNativeDecision LiteralNativeSentence
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2
abbrev U (n:Nat):Word:=List.replicate n true

def input (x:Word)(k:Nat):Word:=pairRaw (U k) x
def chosen (ok:Word→Bool)(x:Word):Nat→Nat
  | 0=>0
  | k+1=>if ok (input x (k+1)) then k+1 else chosen ok x k

theorem chosen_le (ok:Word→Bool)(x:Word)(n:Nat):chosen ok x n≤n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [chosen];split <;> omega

theorem chosen_ready (ok:Word→Bool)(x:Word)(n:Nat)(h0:ok (input x 0)=true):
    ok (input x (chosen ok x n))=true:=by
  induction n with
  | zero=>exact h0
  | succ n ih=>rw [chosen];split <;> simp_all

theorem chosen_ge (ok:Word→Bool)(x:Word)(n k:Nat)(hk:k≤n)(h:ok (input x k)=true):
    k≤chosen ok x n:=by
  induction n with
  | zero=>exact hk
  | succ n ih=>
    rw [chosen]
    split
    · omega
    · have hne:k≠n+1:=by intro he;subst k;contradiction
      exact ih (by omega)

def state (x:Word)(i k:Nat):Word:=encode [x,U i,U k]
def init (x:Word):Word:=state x 0 0
def nextIndex (w:Word):Word:=nth 1 w++[true]
def nextInput (w:Word):Word:=pairRaw (nextIndex w) (nth 0 w)
def nextBest (ok:Word→Bool)(w:Word):Word:=
  if ok (nextInput w) then nextIndex w else nth 2 w
def body (ok:Word→Bool):Word→Word:=packFields [nth 0,nextIndex,nextBest ok]

theorem init_rep:WRep init:=by
  change WRep (packFields [id,fun _=>[],fun _=>[]])
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact PCMIdentity.identity_rep
  · exact ProducerBasic.const_rep []
  · exact ProducerBasic.const_rep []

theorem nextIndex_rep:WRep nextIndex:=
  ProducerClockFields.append_rep _ _ (nth_rep 1) (ProducerBasic.const_rep [true])
theorem nextInput_rep:WRep nextInput:=
  PCMPairFull.pair _ _ nextIndex_rep (nth_rep 0)
theorem nextBest_rep (ok:Word→Bool)(ho:BRep ok):WRep (nextBest ok):=
  PCMConditionalWord.ifWord_rep _ _ _ (PCMBooleanComp.boolComp ok nextInput ho nextInput_rep)
    nextIndex_rep (nth_rep 2)
theorem body_rep (ok:Word→Bool)(ho:BRep ok):WRep (body ok):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact nth_rep 0
  · exact nextIndex_rep
  · exact nextBest_rep ok ho

theorem body_exact (ok:Word→Bool)(x:Word)(i k:Nat):
    body ok (state x i k)=state x (i+1) (if ok (input x (i+1)) then i+1 else k):=by
  have h0:nth 0 (state x i k)=x:=nth_encode _ _ (by simp)
  have h1:nth 1 (state x i k)=U i:=nth_encode _ _ (by simp)
  have h2:nth 2 (state x i k)=U k:=nth_encode _ _ (by simp)
  have he:U i++[true]=U (i+1):=by simp [U,List.replicate_add]
  unfold body packFields nextBest nextInput nextIndex
  simp only [List.map_cons,List.map_nil,h0,h1,h2,he]
  unfold state input
  split <;> rfl

theorem recurrence_exact (ok:Word→Bool)(x:Word)(i:Nat):
    recurrence init (body ok) x i=state x i (chosen ok x i):=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [recurrence,ih,body_exact,chosen]

theorem recurrence_bound (ok:Word→Bool)(x:Word)(i:Nat)(hi:i≤x.length):
    (recurrence init (body ok) x i).length≤(x.length+2)^4:=by
  rw [recurrence_exact,state,ConePack.encode_exact]
  have hk:=chosen_le ok x i
  have hb:2≤x.length+2:=by omega
  have h6:8≤(x.length+2)^3:=(by decide:8≤2^3).trans (Nat.pow_le_pow_left hb 3)
  have h8:8*(x.length+2)≤(x.length+2)^4:=by
    rw [show (4:Nat)=3+1 by decide,Nat.pow_succ]
    exact Nat.mul_le_mul_right (x.length+2) h6
  simp [U]
  omega

def rank (ok:Word→Bool)(x:Word):Nat:=chosen ok x x.length

theorem rank_rep (ok:Word→Bool)(ho:BRep ok):WRep (fun x=>U (rank ok x)):=by
  obtain ⟨f,hf,he⟩:=guarded_iteration_exact 4 init (body ok) init_rep (body_rep ok ho)
  let arg:=fun x:Word=>pairRaw (U x.length) x
  have ha:WRep arg:=PCMPairFull.pair _ _ ProducerBasic.unary_rep PCMIdentity.identity_rep
  have h:=wordComp (nth 2) (fun x=>f (arg x)) (nth_rep 2) (wordComp f arg hf ha)
  have E:(fun x=>nth 2 (f (arg x)))=(fun x=>U (rank ok x)):=by
    funext x
    unfold arg
    rw [he x.length x (fun i hi=>recurrence_bound _ _ _ hi),recurrence_exact]
    exact nth_encode _ _ (by simp)
  rwa [E] at h

/-- Only eventual success of each *fixed* prefix is needed. The
runtime algorithm need not run or compile unbounded-index routines;
the success predicate is a genuine represented bounded check. -/
theorem rank_cofinal (ok:Word→Bool)
    (eventual:∀ k,∃ M,∀ m≥M,ok (input (physical m) k)=true):CofinalRank (rank ok):=by
  intro k
  obtain ⟨M,hM⟩:=eventual k
  refine ⟨max M k,fun m hm=>?_⟩
  apply chosen_ge
  · have h:=Nat.le_trans (Nat.le_max_right M k) hm
    simpa [physical] using h
  · exact hM m (Nat.le_trans (Nat.le_max_left M k) hm)

/-- A candidate compiler provides a ready flag and a bounded output
function on raw input (unary rank,coordinate x). Only ready candidates
must agree with the actual whole controller word. Candidate zero
provides the canonical rank-zero fallback. -/
structure Candidate (N:GlobalLanes) where
  ready : Word→Bool
  output : Word→Word
  ready_rep : BRep ready
  output_rep : WRep output
  zero_ready : ∀ x,ready (input x 0)=true
  exact : ∀ m k,ready (input (physical m) k)=true →
    output (input (physical m) k)=controllerWord N (fun _=>k) (physical m)
  eventual : ∀ k,∃ M,∀ m≥M,ready (input (physical m) k)=true

def selected (N:GlobalLanes)(C:Candidate N)(x:Word):Word:=
  C.output (input x (rank C.ready x))

theorem selected_rep (N:GlobalLanes)(C:Candidate N):WRep (selected N C):=
  wordComp C.output _ C.output_rep
    (PCMPairFull.pair _ _ (rank_rep C.ready C.ready_rep) PCMIdentity.identity_rep)

theorem selected_exact (N:GlobalLanes)(C:Candidate N)(m:Nat):
    selected N C (physical m)=controllerWord N (rank C.ready) (physical m):=by
  unfold selected
  exact C.exact m (rank C.ready (physical m))
    (chosen_ready C.ready (physical m) _ (C.zero_ready _))

/-- No independent schedule hypothesis, closure hypothesis or
variable-prefix code representation hypothesis remains once the
actual bounded candidate compiler is supplied. -/
theorem literal_candidate (pcm:PCM V FP PS H PC)
    (N:GlobalLanes)(C:Candidate N)(hn:¬NativeClockedSAT):
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=
  literal_fair_wrep pcm N (rank C.ready) (rank_cofinal _ C.eventual)
    (selected N C) (selected_rep N C) (selected_exact N C) hn

#print axioms chosen_le
#print axioms chosen_ready
#print axioms chosen_ge
#print axioms init_rep
#print axioms nextIndex_rep
#print axioms nextInput_rep
#print axioms nextBest_rep
#print axioms body_rep
#print axioms body_exact
#print axioms recurrence_exact
#print axioms recurrence_bound
#print axioms rank_rep
#print axioms rank_cofinal
#print axioms selected_rep
#print axioms selected_exact
#print axioms literal_candidate
end ATG.PaperII.PCMFairScan1065
