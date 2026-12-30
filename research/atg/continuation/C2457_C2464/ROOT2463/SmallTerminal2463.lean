import SelectedStage2463
import AdviceLiteralSAT

/-! Canonical bounded native time is an actual polynomial-magnitude
advice coordinate of the full numeric hull. Chosen histories are not
arbitrary polynomial-bit advice; their explicit producers are separate. -/
namespace ATG.PaperII.BatchPhysical2451
open ATG.AdviceNative2431
open ATG.PaperII.BatchPrefixRuntime (full full_length K commonDegree)
open PaperI.Native Loader
open CanonicalRecords (records boundedTime)
open Filter
open PNP.TM (TM)
noncomputable section
set_option maxHeartbeats 1800000

theorem small_le2463 (U:Ultrafilter Nat){x y:Seq}(hy:Small U y)
    (h:∀ᶠ m in (U:Filter Nat),x m≤y m):Small U x := by
  obtain ⟨d,hd⟩:=hy
  exact ⟨d,(h.and hd).mono (fun _ h=>h.1.trans h.2)⟩

theorem small_pow2463 (U:Ultrafilter Nat){x:Seq}(hx:Small U x)(e:Nat):
    Small U (fun m=>x m^e) := by
  induction e with
  | zero => simpa using small_const U 1
  | succ e ih =>
    simpa only [pow_succ] using small_mul U ih hx

theorem small_seed2463 (U:Ultrafilter Nat):Small U (fun m=>m) :=
  ⟨1,Filter.Eventually.of_forall (by intro m; simp)⟩

theorem small_size2463 (U:Ultrafilter Nat){F:Seq}(hF:represented U F):
    Small U (fun m=>(F m).size):=represented_size U hF

theorem raw_length2463 (x:Nat):(rawOf x).length≤x.size:=by
  unfold rawOf
  rw [←Nat.size_eq_bits_len]
  simp

theorem full_seed_length2463 (m:Nat)(F:Bits):
    (full (List.replicate m true) F).length=m+F.length+1:=by
  rw [full_length]
  simp [K]
  omega

def exteriorHorizon (F:Seq)(e:Nat):Seq:=
  fun m=>(m+(F m).size+3)^e

theorem exteriorHorizon_small (U:Ultrafilter Nat)(F:Seq)(hF:represented U F)(e:Nat):
    Small U (exteriorHorizon F e):=
  small_pow2463 U (small_add U (small_add U (small_seed2463 U) (small_size2463 U hF))
    (small_const U 3)) e

def terminalTime {n:Nat}(body:TM n)(F:Seq)(e:Nat):Seq:=
  fun m=>boundedTime (solverCode body m) (rawOf (F m)) (exteriorHorizon F e m)

/-- From genuine linked halting at a fixed exterior degree, obtain
actual canonical terminal time and canonical native record semantics
on the same large set. The internal degree, code and rank are fixed
by seed, not selected afresh for a query. -/
theorem eventual_small_terminal {n:Nat}(body:TM n)(U:Ultrafilter Nat)
    (hu:BatchModel.Unbounded (PCMFiniteModel.asLarge U))
    (F:Seq)(hF:represented U F)(v:Bool)(d:Nat)
    (hr:∀ᶠ m in (U:Filter Nat),∃ k,
      k≤((full (List.replicate m true) (rawOf (F m))).length+2)^d ∧
      (PNP.TM.steps (linked body)
          (PNP.TM.initConfig (linked body) (full (List.replicate m true) (rawOf (F m)))) k).state=.halted (verdict v)):
    ∃ e:Nat, Small U (terminalTime body F e) ∧
      ∀ᶠ m in (U:Filter Nat),∃ W,
        Term (solverCode body m) (rawOf (F m)) (commonDegree (List.replicate m true))
          (terminalTime body F e m)
          (records (solverCode body m) (rawOf (F m)) (terminalTime body F e m)) W ∧
        ((records (solverCode body m) (rawOf (F m)) (terminalTime body F e m)).getD
          (terminalTime body F e m)
          (initial .decision (some (solverCode body m)) (terminalTime body F e m))).state=
            if v then (solverCode body m).q else (solverCode body m).q+1 := by
  obtain ⟨e,he,hcompile⟩:=bounded_linked_native body d
  have htail:∀ᶠ m in (U:Filter Nat),e≤m:=hu e
  have hdata:∀ᶠ m in (U:Filter Nat),∃ T W,
      T≤exteriorHorizon F e m ∧
      Term (solverCode body m) (rawOf (F m)) (commonDegree (List.replicate m true)) T
        (records (solverCode body m) (rawOf (F m)) T) W ∧
      ((records (solverCode body m) (rawOf (F m)) T).getD T
        (initial .decision (some (solverCode body m)) T)).state=
          if v then (solverCode body m).q else (solverCode body m).q+1 := by
    apply (htail.and hr).mono
    intro m hm
    obtain ⟨k,hk,hs⟩:=hm.2
    obtain ⟨T,W,hT,hterm,hstate⟩:=hcompile m (rawOf (F m)) k v (by omega) hk hs
    have hb:((full (List.replicate m true) (rawOf (F m))).length+2)^e≤exteriorHorizon F e m:=by
      unfold exteriorHorizon
      rw [full_seed_length2463]
      apply Nat.pow_le_pow_left
      have hh:=raw_length2463 (F m)
      omega
    exact ⟨T,W,hT.trans hb,hterm,hstate⟩
  refine ⟨e,?_,?_⟩
  · apply small_le2463 U (exteriorHorizon_small U F hF e)
    apply hdata.mono
    intro m hm
    obtain ⟨T,W,hT,hterm,hstate⟩:=hm
    have htime:terminalTime body F e m=T:=
      CanonicalRecords.boundedTime_exact _ _ _ _ _ _ _ (solverCode_legal body m) hterm hT
    rw [htime]
    exact hT
  · apply hdata.mono
    intro m hm
    obtain ⟨T,W,hT,hterm,hstate⟩:=hm
    have htime:terminalTime body F e m=T:=
      CanonicalRecords.boundedTime_exact _ _ _ _ _ _ _ (solverCode_legal body m) hterm hT
    rw [htime]
    exact ⟨W,hterm,hstate⟩

#print axioms exteriorHorizon_small
#print axioms eventual_small_terminal
end
end ATG.PaperII.BatchPhysical2451
