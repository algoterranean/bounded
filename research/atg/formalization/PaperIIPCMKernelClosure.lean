import PaperIIPCMCutoff
import PaperIIPCMSizeSynthesis

/-! Ordinary native programming bridge reduced to generic composition and
a short list of concrete actual kernels. In particular no separate
tailP/initP/positiveP/qClosure/producerFP/permitP assumptions.
Kernel compiler obligations are still explicit, not disguised as
established native code universality. -/
namespace ATG.PaperII.PCMKernelClosure
open PCMEnum PCMClocked PCMClockedChecker PCMNumericTrace PCMLiteralLearner
open PCMClosure PCMFinite PCMFiniteModel
open PaperI.Native ConePack Set Filter

-- Domain of these ordinary functions is marker-stripped input.
def WRep (f : Word→Word) : Prop :=
  ∃ r : Routine, ∀ x, searchValue r (mark x)=mark (f x)
def BRep (f : Word→Bool) : Prop :=
  ∃ r : Routine, ∀ x, decisionValue r (mark x)=f x

def searchRaw (r : Routine) : Word→Word := fun w => searchValue r (mark w)
def decisionRaw (r : Routine) : Word→Bool := fun w => decisionValue r (mark w)

theorem decisionRaw_rep (r : Routine) : BRep (decisionRaw r) := ⟨r,fun _ => rfl⟩

def pairRaw (a b : Word) : Word := (unmark (RawParser.pairEncode a b)).getD []
def strip (w : Word) : Word := (unmark w).getD []
def left (w : Word) : Word := ((RawParser.readPair (mark w)).map Prod.fst).getD []
def right (w : Word) : Word := ((RawParser.readPair (mark w)).map Prod.snd).getD []

theorem mark_pairRaw (a b : Word) : mark (pairRaw a b)=RawParser.pairEncode a b := by
  simp [pairRaw,RawParser.pairEncode,mark,unmark]

theorem left_pair (a b : Word) : left (pairRaw a b)=a := by
  simp [left,mark_pairRaw,RawParser.readPair_complete]

theorem right_pair (a b : Word) : right (pairRaw a b)=b := by
  simp [right,mark_pairRaw,RawParser.readPair_complete]

def eqPair (w : Word) : Bool := left w == right w
def verifyPair (w : Word) : Bool := V (left w) (right w)
def asBit (b : Bool) : Word := [b]

def tabulate (f : Word→Word) (x : Word) : Word :=
  encode ((List.range (x.length+1)).map (fun i => f (List.replicate i true)))

def permitKernel (r : Nat) (x : Word) : Bool :=
  let u := left x
  let bs := (decode (right x)).getD []
  PCMExecutable.permit (fun _ j => (bs[j]?.getD []) == [true]) r u.length

def makeKernel (r : Nat) (x : Word) : Word :=
  strip (PCMPayload.makeCert r (left x).length (left (strip (right x))) (right (strip (right x))))

/-- Explicit standard programming primitives and the two nontrivial
actual resource kernels. No arbitrary all-FP compiler axiom. -/
structure Kernels : Prop where
  runSearch : ∀ r : Routine, WRep (searchRaw r)
  identity : WRep id
  marker : WRep mark
  stripMarker : WRep strip
  leftProjection : WRep left
  rightProjection : WRep right
  wordComp : ∀ f g, WRep f → WRep g → WRep (fun x => f (g x))
  boolComp : ∀ f g, BRep f → WRep g → BRep (fun x => f (g x))
  pair : ∀ f g, WRep f → WRep g → WRep (fun x => pairRaw (f x) (g x))
  conjunction : ∀ f g, BRep f → BRep g → BRep (fun x => f x && g x)
  eq : BRep eqPair
  verify : BRep verifyPair
  boolWord : ∀ f, BRep f → WRep (fun x => asBit (f x))
  table : ∀ f, WRep f → WRep (tabulate f)
  permit : ∀ r, BRep (permitKernel r)
  produce : ∀ r, WRep (makeKernel r)

theorem FP_of_WRep {f : Word→Word} (h : WRep f) :
    FP (fun m => mark (f (List.replicate m true))) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨wordCode (encodeRoutine r),fun m => ?_⟩
  unfold H PCMBatch.unaryInput
  rw [routineAt_surjective]
  exact hr _

theorem PS_of_BRep {f : Word→Bool} {N : Nat→Prop} (h : BRep f)
    (he : ∀ m, f (List.replicate m true)=true ↔ N m) : PS N := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,fun m => by rw [PCMBatch.unaryInput,hr]; exact he m⟩

theorem qClosure (K : Kernels) (i : Nat) (s : Routine) :
    ∃ q : Routine, ∀ m F c,
      decisionValue q (PCMChecker.queryInput m F c)=true ↔
        decisionValue s (PCMBatch.unaryInput m)=true ∧ F=H i m := by
  let f := fun x => left (strip (right x))
  let g := fun x => searchRaw (routineAt i) (left x)
  let pred := fun x => decisionRaw s (left x) && eqPair (pairRaw (f x) (g x))
  have hF : WRep f := K.wordComp left _ K.leftProjection (K.wordComp strip right K.stripMarker K.rightProjection)
  have hG : WRep g := K.wordComp _ _ (K.runSearch _) K.leftProjection
  have hP : BRep pred := K.conjunction _ _
    (K.boolComp _ _ (decisionRaw_rep s) K.leftProjection)
    (K.boolComp _ _ K.eq (K.pair _ _ hF hG))
  obtain ⟨q,hq⟩ := hP
  refine ⟨q,fun m F c => ?_⟩
  let a := List.replicate m true
  let x := pairRaw a (RawParser.pairEncode F c)
  have hx : mark x=PCMChecker.queryInput m F c := mark_pairRaw _ _
  rw [←hx,hq]
  have he : strip (RawParser.pairEncode F c)=pairRaw F c := rfl
  simp [pred,f,g,x,left_pair,right_pair,he,eqPair,decisionRaw,searchRaw,a,PCMBatch.unaryInput,H]

theorem producerFP (K : Kernels) (r i : Nat) :
    FP (fun m => PCMPayload.makeCert r m (H i m) (H 0 m)) := by
  let inner := fun x => pairRaw (searchRaw (routineAt i) x) (searchRaw (routineAt 0) x)
  let outer := fun x => pairRaw x (mark (inner x))
  have hinner : WRep inner := K.pair _ _ (K.runSearch _) (K.runSearch _)
  have houter : WRep outer := K.pair id _ K.identity (K.wordComp _ _ K.marker hinner)
  have hp : WRep (fun x => makeKernel r (outer x)) := K.wordComp _ _ (K.produce r) houter
  have h := FP_of_WRep hp
  -- The generated data are exact length-delimited words.
  have hs : ∀ a b, strip (mark (pairRaw a b))=pairRaw a b := by
    intro a b
    simp [strip,unmark_mark]
  have hmark : ∀ r m F c, mark (strip (PCMPayload.makeCert r m F c))=PCMPayload.makeCert r m F c := by
    intro r m F c
    unfold PCMPayload.makeCert PCMCheckerWord.encodePayload
    rw [ConePack.encode]
    simp [strip,RawParser.pairEncode,mark,unmark]
  simpa [makeKernel,outer,inner,left_pair,right_pair,hs,searchRaw,H,PCMBatch.unaryInput,hmark] using h

theorem positiveP (K : Kernels) (N : Nat→Prop) (i j : Nat) (hN : PS N) :
    PS (fun m => N m ∧ V (H i m) (H j m)=true) := by
  obtain ⟨s,hs⟩ := hN
  let vf := fun x => verifyPair (pairRaw (searchRaw (routineAt i) x) (searchRaw (routineAt j) x))
  have hv : BRep vf := K.boolComp _ _ K.verify
    (K.pair _ _ (K.runSearch _) (K.runSearch _))
  let p := fun x => decisionRaw s x && vf x
  have hp : BRep p := K.conjunction _ _ (decisionRaw_rep _) hv
  apply PS_of_BRep hp
  intro m
  simp [p,vf,verifyPair,left_pair,right_pair,decisionRaw,searchRaw,←hs m,H,PCMBatch.unaryInput]

theorem tailP (K : Kernels) (N : Nat→Prop) (n : Nat) (hN : PS N) :
    PS (fun m => N m ∧ n<m) := by
  obtain ⟨s,hs⟩ := hN
  obtain ⟨t,ht⟩ := PCMCutoff.native_cutoff_P n
  have hp := K.conjunction (decisionRaw s) (decisionRaw t) (decisionRaw_rep _) (decisionRaw_rep _)
  apply PS_of_BRep hp
  intro m
  simp [decisionRaw,←hs m,←ht m,PCMBatch.unaryInput]

theorem permitP (K : Kernels) (r : Nat) :
    PS (fun m => PCMExecutable.permit S r m=true) := by
  let f := fun x => asBit (decisionRaw (specAt r).1 x)
  let tab := tabulate f
  let g := fun x => pairRaw x (tab x)
  have hf : WRep f := K.boolWord _ (decisionRaw_rep _)
  have htab : WRep tab := K.table _ hf
  have hg : WRep g := K.pair id _ K.identity htab
  have hp : BRep (fun x => permitKernel r (g x)) := K.boolComp _ _ (K.permit r) hg
  apply PS_of_BRep hp
  intro m
  have he : ∀ j, j≤m →
      S r j = (((List.range (m+1)).map (fun i => asBit (S r i)))[j]?.getD [] == [true]) := by
    intro j hj
    have hj' : j<m+1 := by omega
    cases h : S r j <;> simp [List.getElem?_range hj',asBit,h]
  have hperm := PCMChecker.permit_local_eq actualEvents S
    (fun _ j => (((List.range (m+1)).map (fun i => asBit (S r i)))[j]?.getD [] == [true])) r m he
  rw [←PCMExecutable.permit_exact,←PCMExecutable.permit_exact] at hperm
  simp [permitKernel,g,tab,tabulate,left_pair,right_pair,decode_complete,f,decisionRaw]
  -- all explicit membership list bits agree for j≤m.
  simpa [List.getElem?_map] using hperm.symm

/-- Use the actual infinite native cutoff region m>0 as the initial
region. No separate representability of the constant-true predicate
is required. -/
theorem concrete_pcm_lcc_kernel (K : Kernels) (pcm : PCM V FP PS H PC) :
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R := by
  let steps := selectSteps V H H PCMExecutable.R PS
    (pcm_has_steps actualEvents S V H H Q PCMExecutable.R FP PS PC pcm H_FP
      (concrete_tailoring (qClosure K)) (concrete_certifies (producerFP K))
      (positiveP K) (fun r => by simpa [PCMExecutable.permit_exact] using permitP K r) (tailP K))
  let initial : Region PS :=
    ⟨fun m => 0<m,PCMCutoff.native_cutoff_P 0,fun n => ⟨n+1,by omega,by omega⟩⟩
  let regions := fun i => (buildChain V H H PCMExecutable.R PS steps initial i).pred
  obtain ⟨U,hregions,htails⟩ := nested_ultrafilter regions
    (chain_subset V H H PCMExecutable.R PS steps initial)
    (fun i => (buildChain V H H PCMExecutable.R PS steps initial i).infinite)
  refine ⟨U,htails,?_⟩
  exact chain_lcc V H H PCMExecutable.R PS steps initial (asLarge U) hregions htails
    (uniform_eventual_compatibility actualEvents S V H Q PCMExecutable.R (fun _ _ _ => Iff.rfl)
      PCMExecutable.R_sound)

#print axioms mark_pairRaw
#print axioms qClosure
#print axioms producerFP
#print axioms positiveP
#print axioms tailP
#print axioms permitP
#print axioms concrete_pcm_lcc_kernel
end ATG.PaperII.PCMKernelClosure
