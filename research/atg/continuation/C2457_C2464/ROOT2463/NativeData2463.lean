import SmallTerminal2463
import AdviceI3Solver2455

/-! NativeSolverData assembly from actual names and literal polynomial
linked executions. Each number coordinate (including terminal time)
is in the polynomial-magnitude advice hull. The record and code strings
are obtained through explicit historical producers, whose WRep-to-formed
transfer is proved separately. No model truth or induction is assumed. -/
namespace ATG.PaperII.BatchPhysical2451
open ATG.AdviceNative2431
open ATG.PaperII.BatchPrefixRuntime (full commonDegree code rankName traceName clockName
    codeName_bits rankName_bits traceName_bits clockName_bits staticName_exact)
open PaperI.Native Loader
open PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.TransitionProof
open ATG.TwoSorted
open ATG.BinaryPVCut (decodeBits)
open CanonicalRecords (records)
open Filter
open PNP.TM (TM)
noncomputable section
set_option maxHeartbeats 1800000

def codeSeq {n:Nat}(body:TM n):Seq:=
  fun m=>decodeBits (markedCode .decision (solverCode body m))

def rankSeq {n:Nat}(body:TM n):Seq:=
  fun m=>decodeBits (rankName (solverCode body m))

def qSeq {n:Nat}(body:TM n):Seq:=fun m=>(solverCode body m).q

def widthSeq {n:Nat}(body:TM n):Seq:=fun m=>width ((solverCode body m).q)

def degSeq : Seq:=fun m=>commonDegree (List.replicate m true)

def traceSeq {s:Nat}(body:TM s)(F t:Seq):Seq:=fun m=>
  decodeBits (traceName (solverCode body m) (rawOf (F m)) (t m)
    (records (solverCode body m) (rawOf (F m)) (t m)))

def clockSeq2463 (F t:Seq):Seq:=fun m=>
  decodeBits (clockName ((rawOf (F m)).length+2) (t m) (degSeq m))

theorem qSeq_exact {n:Nat}(body:TM n)(m:Nat):
    qSeq body m=(sourceCode body).q*(m+2) := by
  unfold qSeq solverCode code ATG.PaperII.FixedInput.Q ATG.PaperII.FixedInput.W
  simp

theorem qSeq_small {n:Nat}(body:TM n)(U:Ultrafilter Nat):Small U (qSeq body):=by
  have h:=small_mul U (small_const U (sourceCode body).q)
    (small_add U (small_seed2463 U) (small_const U 2))
  exact small_congr U h (Filter.Eventually.of_forall (qSeq_exact body))

theorem widthSeq_small {n:Nat}(body:TM n)(U:Ultrafilter Nat):Small U (widthSeq body):=by
  apply small_le2463 U (small_add U (qSeq_small body U) (small_const U 2))
  apply Filter.Eventually.of_forall
  intro m
  unfold widthSeq qSeq width
  have h:=Nat.log2_le_self ((solverCode body m).q+1)
  omega

theorem degSeq_exact (m:Nat):degSeq m=(m+2)^2:=by simp [degSeq,commonDegree]

theorem degSeq_small (U:Ultrafilter Nat):Small U degSeq:=
  ⟨2,Filter.Eventually.of_forall (fun m=> (degSeq_exact m).le)⟩

theorem degSeq_pos (m:Nat):1≤degSeq m:=by rw [degSeq_exact]; exact Nat.one_le_pow _ _ (by omega)

theorem rawLength_small (U:Ultrafilter Nat)(F:Seq)(hF:represented U F):
    Small U (fun m=>(rawOf (F m)).length):=
  small_le2463 U (small_size2463 U hF) (Filter.Eventually.of_forall (fun m=>raw_length2463 (F m)))

/-- The precise four actual output-name transfers needed in the full hull.
The WRep→formed theorem proves these using the emitted name routines.
The condition does not postulate primitive semantic FP symbols. -/
structure Names {s:Nat}(body:TM s)(U:Ultrafilter Nat):Prop where
  codeRep : represented U (codeSeq body)
  rankRep : represented U (rankSeq body)
  traceRep : ∀ F t,represented U F → Small U t → represented U (traceSeq body F t)
  clockRep : ∀ F t,represented U F → Small U t → represented U (clockSeq2463 F t)

/-- Linked actual native positive solver test: fixed exterior polynomial
per represented input, and a fixed correct Boolean on a large set.
No physical histories are presumed, and the old tape equality contract
does not occur in this definition. -/
def LinkedSound {s:Nat}(body:TM s)(U:Ultrafilter Nat):Prop:=
  ∀ F:SR U,(∀ᶠ m in (U:Filter Nat),F.val m≠0) →
  ∃ (v:Bool) (d:Nat),
    (∀ᶠ m in (U:Filter Nat),∃ k,
      k≤((full (List.replicate m true) (rawOf (F.val m))).length+2)^d ∧
      (PNP.TM.steps (linked body)
          (PNP.TM.initConfig (linked body) (full (List.replicate m true) (rawOf (F.val m)))) k).state=.halted (verdict v)) ∧
    (v=true↔satCoords F)

theorem nativeData_of_linked {s:Nat}(body:TM s)(U:Ultrafilter Nat)
    (hu:BatchModel.Unbounded (PCMFiniteModel.asLarge U))
    (N:Names body U)(H:LinkedSound body U):Nonempty (NativeSolverData U):=by
  refine ⟨{
    code:=⟨codeSeq body,N.codeRep⟩
    rank:=⟨rankSeq body,N.rankRep⟩
    q:=⟨qSeq body,qSeq_small body U⟩
    b:=⟨widthSeq body,widthSeq_small body U⟩
    degree:=⟨degSeq,degSeq_small U⟩
    degree_pos:=Filter.Eventually.of_forall degSeq_pos
    staticOK:=?_
    physical:=?_ }⟩
  · apply Filter.Eventually.of_forall
    intro m
    change Eval listModel (bodyEnv (qSeq body m) (widthSeq body m))
      (fun i=>if i=0 then (codeSeq body m).bits else (rankSeq body m).bits)
      (staticFormula .decision)
    simp only [qSeq,widthSeq,codeSeq,rankSeq,codeName_bits,rankName_bits]
    exact staticName_exact _ (solverCode_legal body m)
  · intro F hn
    obtain ⟨v,d,hr,hsat⟩:=H F hn
    obtain ⟨e,ht,hterm⟩:=eventual_small_terminal body U hu F.val F.property v d hr
    let t:=terminalTime body F.val e
    refine ⟨v,⟨t,ht⟩,⟨qSeq body,qSeq_small body U⟩,⟨widthSeq body,widthSeq_small body U⟩,
      ⟨fun m=>(rawOf (F.val m)).length,rawLength_small U F.val F.property⟩,
      ⟨traceSeq body F.val t,N.traceRep F.val t F.property ht⟩,
      ⟨clockSeq2463 F.val t,N.clockRep F.val t F.property ht⟩,?_,?_,hsat⟩
    · apply (hterm.and hn).mono
      intro m hm
      obtain ⟨W,hTerm,hState⟩:=hm.1
      have hp:=coordinate_packet_of_term body m F.val (rawOf (F.val m)) (t m)
        (records (solverCode body m) (rawOf (F.val m)) (t m)) W v
        (rawOf_mark _ hm.2).symm hTerm hState
      exact hp.2.1
    · apply (hterm.and hn).mono
      intro m hm
      obtain ⟨W,hTerm,hState⟩:=hm.1
      have hp:=coordinate_packet_of_term body m F.val (rawOf (F.val m)) (t m)
        (records (solverCode body m) (rawOf (F.val m)) (t m)) W v
        (rawOf_mark _ hm.2).symm hTerm hState
      exact hp.2.2

#print axioms qSeq_small
#print axioms widthSeq_small
#print axioms degSeq_small
#print axioms nativeData_of_linked
end
end ATG.PaperII.BatchPhysical2451
