import PaperIIPCMFixedLane
import PaperIIPCMLCCSourceBridge

/-! Preserve the descriptor chosen in the PCM finite-coverage step. The
negative branch outputs a certificate of a SINGLE external ordinal r on
the entire refined infinite region, rather than merely a pointwise
existential ordinal. The selected region chain retains this stronger
statement before passing to its nonprincipal ultrafilter. -/
namespace ATG.PaperII.PCMFixedLaneModel
open PCMFixedLane PCMKernelClosure PCMNativeComplete PCMEnum PCMClockedChecker
open PCMClosure PCMFinite PCMFiniteModel PCMLiteralLearner PCMPayload PCMNumericTrace
open Set Filter
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def NegativeFacts (r m i b:Nat):Prop :=
  H b m=makeCert r m (H i m) (H 0 m) ∧
  PCMExecutable.permit S r m=true ∧ Q r m (H i m) (H 0 m)=true ∧
  (∀ j,j<r→V (H i m) (H j m)=false) ∧ RLane r m (H i m) (H b m)=true

def LaneCoverage (U:Large Nat):Prop :=
  ∀ i, (∃ a,U.mem (fun m=>V (H i m) (H a m)=true)) ∨
    (∃ r b,U.mem (fun m=>NegativeFacts r m i b))

structure LaneStep (i:Nat) (N:Region PS) where
  next : Region PS
  subset : ∀ m,next.pred m→N.pred m
  covered : (∃ a,∀ m,next.pred m→V (H i m) (H a m)=true) ∨
    (∃ r b,∀ m,next.pred m→NegativeFacts r m i b)

/-- Actual fixed-ordinal producer retained throughout the refinement. -/
theorem lane_step (pcm:PCM V FP PS H PC) (i:Nat) (N:Region PS):
    Nonempty (LaneStep i N) := by
  let K:=nativeKernels
  rcases pcm (H i) (H_FP i) N.pred N.isP N.infinite with ⟨j,hj⟩ | hs
  · exact ⟨⟨⟨fun m=>N.pred m ∧ V (H i m) (H j m)=true,
      positiveP K N.pred i j N.isP,hj⟩,fun m hm=>hm.1,
      Or.inl ⟨j,fun m hm=>hm.2⟩⟩⟩
  · obtain ⟨N',b,hP',hInf',hsub,hpc,hmod⟩:=hs
    obtain ⟨r,hS,hb,hC,hQ⟩:=concrete_tailoring (qClosure K) i N' b hP' hpc hmod
    have hv : ValidSpec (conflict:=C) (bound:=bound) r := by
      intro j hconf
      obtain ⟨m,hm⟩:=hconf
      obtain ⟨B,hB,ls,hnd,hlen,hmem⟩:=hmod j ⟨m,(hC j m).mp hm⟩
      refine ⟨B,by rw [hb j,hB],ls,hnd,hlen,?_⟩
      intro n hn
      exact hmem n ((hC j n).mp hn).1 ((hC j n).mp hn).2
    have hiS : InfiniteOn (fun m=>S r m=true) := by
      intro n
      obtain ⟨m,hm,h⟩:=hInf' n
      exact ⟨m,hm,(hS m).mpr h⟩
    have hi:=valid_infinite_permits actualEvents hv hiS
    have hfin : ∀ j,j<r→∃ n,∀ m,n≤m→
        ¬(C r j m ∧ PCMFinite.permit actualEvents S r m=true) := by
      intro j _
      obtain ⟨n,hn⟩:=finite_conflict_tail actualEvents S r j
      exact ⟨n+1,fun m hm=>hn m (by omega)⟩
    obtain ⟨n,hn⟩:=finite_uniform r hfin
    obtain ⟨l,hl⟩:=producerFP K r i
    let D : Nat→Prop:=fun m=>PCMFinite.permit actualEvents S r m=true ∧ n<m
    have hDp : PS D := tailP K _ n (by simpa only [PCMExecutable.permit_exact] using permitP K r)
    have hDi : InfiniteOn D := by
      intro k
      obtain ⟨m,hm,hp⟩:=hi (max k n)
      exact ⟨m,by omega,hp,by omega⟩
    refine ⟨⟨⟨D,hDp,hDi⟩,?_,Or.inr ⟨r,l,?_⟩⟩⟩
    · intro m hm
      have hs:=((permit_iff actualEvents).mp hm.1).2.2.1
      exact hsub m ((hS m).mp hs)
    · intro m hm
      have hs:=((permit_iff actualEvents).mp hm.1).2.2.1
      have hmem: N' m := (hS m).mp hs
      have hp : PCMExecutable.permit S r m=true := by
        simpa only [PCMExecutable.permit_exact] using hm.1
      have hq:=hQ m hmem
      have hf : ∀ j,j<r→V (H i m) (H j m)=false := by
        intro j hj
        cases he:V (H i m) (H j m) with
        | false=>rfl
        | true=>
          exfalso
          exact hn m (by omega) j hj ⟨(hC j m).mpr ⟨hmem,he⟩,hm.1⟩
      refine ⟨hl m,hp,hq,hf,?_⟩
      rw [hl]
      exact makeCert_lane r m (H i m) (H 0 m) hp hq hf

noncomputable def laneSelect (pcm:PCM V FP PS H PC) (i:Nat) (N:Region PS):LaneStep i N :=
  Classical.choice (lane_step pcm i N)

def initial : Region PS :=
  ⟨fun m=>0<m,PCMCutoff.native_cutoff_P 0,fun n=>⟨n+1,by omega,by omega⟩⟩

noncomputable def laneChain (pcm:PCM V FP PS H PC):Nat→Region PS
  | 0=>initial
  | i+1=>(laneSelect pcm i (laneChain pcm i)).next

theorem lane_chain_subset (pcm:PCM V FP PS H PC) (i m:Nat):
    (laneChain pcm (i+1)).pred m→(laneChain pcm i).pred m :=
  (laneSelect pcm i (laneChain pcm i)).subset m

theorem lane_chain_coverage (pcm:PCM V FP PS H PC) (i:Nat):
    (∃ a,∀ m,(laneChain pcm (i+1)).pred m→V (H i m) (H a m)=true) ∨
    (∃ r b,∀ m,(laneChain pcm (i+1)).pred m→NegativeFacts r m i b) :=
  (laneSelect pcm i (laneChain pcm i)).covered

theorem concrete_lane_lcc (pcm:PCM V FP PS H PC):
    ∃ U:Ultrafilter Nat,(∀ n,{m:Nat|n<m}∈(U:Filter Nat)) ∧
      Compatible (asLarge U) H H V PCMExecutable.R ∧ LaneCoverage (asLarge U) := by
  obtain ⟨U,hregions,htails⟩:=nested_ultrafilter (fun i=>(laneChain pcm i).pred)
    (lane_chain_subset pcm) (fun i=>(laneChain pcm i).infinite)
  refine ⟨U,htails,?_,?_⟩
  · intro i j l
    obtain ⟨n,hn⟩:=uniform_eventual_compatibility actualEvents S V H Q PCMExecutable.R
      (fun _ _ _=>Iff.rfl) PCMExecutable.R_sound j
    exact (asLarge U).mono (fun m hm=>hn m hm (H i m) (H l m)) (htails n)
  · intro i
    rcases lane_chain_coverage pcm i with hp|hn
    · obtain ⟨a,ha⟩:=hp
      exact Or.inl ⟨a,(asLarge U).mono ha (hregions (i+1))⟩
    · obtain ⟨r,b,hb⟩:=hn
      exact Or.inr ⟨r,b,(asLarge U).mono hb (hregions (i+1))⟩

#print axioms lane_step
#print axioms lane_chain_subset
#print axioms lane_chain_coverage
#print axioms concrete_lane_lcc
end ATG.PaperII.PCMFixedLaneModel
