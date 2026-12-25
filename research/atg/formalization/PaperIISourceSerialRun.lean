import PaperIISourceSerialPhase
/-! Actual chronological serial native source execution: first source,
reset both genuine physical work tapes, restore input origin, run
second source retaining all original output. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceSerialRun
open PaperI.Native ATG.PaperII.FairProducer ATG.PaperII.SourceModel ATG.PaperII.SourceSearchTwin
open ATG.PaperII.SourcePackedCells ATG.PaperII.SourcePackedWhole ATG.PaperII.SourcePackedTotal
open ATG.PaperII.SourcePackedResetDone ATG.PaperII.SourcePackedRewindInput ATG.PaperII.SourcePackedFinalCfg
open ATG.PaperII.SourceSerialPhase
abbrev Bits := PaperI.Native.Bits

theorem packed_good_all (T m:Nat) (f:Nat→Nat) (hf:∀ j,f j<3) :
    PCMClockSplice.Good (packed T m f) := by
  intro w hw
  unfold packed ATG.PaperII.KeyMove.tab at hw
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hw
  exact cell_lt _ _ _ hf

theorem blank_good (T:Nat) : PCMClockSplice.Good (blank T) := by
  intro w hw
  have he:w=0:=by simpa [blank,List.mem_replicate] using hw
  simp [he]

theorem packed_length (T m:Nat) (f:Nat→Nat) : (packed T m f).length=T+1 :=
  ATG.PaperII.KeyMove.tab_length _ _

theorem serial_run (P Q:Routine) (x:Bits) (T:Nat)
    (hp:2*firstTime P x+2≤T) (hq:2*firstTime Q x+2≤T) :
    ∃ t≤16*firstTime P x+4*firstTime Q x+x.length+18,
      let c:=iterate (step .search (some (PCMSearchTwin.code (serial P Q))) x)
        (initial .search (some (PCMSearchTwin.code (serial P Q))) T) t
      c.state=(serial P Q).q ∧ c.output=value P x++value Q x := by
  let v:=run (source P) x (firstTime P x)
  have hv:Valid (source P) x (firstTime P x) v:=run_valid _ _ _
  let X:=packed T v.m v.f
  let Y:=packed T v.n v.g
  let Z:=originTape T
  let E:=blank T
  let f:=step .search (some (PCMSearchTwin.code (serial P Q))) x
  let c0:=cfg 0 0 0 0 E E []
  have hX:PCMClockSplice.Good X:=packed_good_all _ _ _ hv.fgood
  have hY:PCMClockSplice.Good Y:=packed_good_all _ _ _ hv.ggood
  have hZ:PCMClockSplice.Good Z:=packed_good_all _ _ _ (fun _=>by decide)
  have hE:PCMClockSplice.Good E:=blank_good T
  have hA:iterate (step .search (some (PCMSearchTwin.code (A P))) x) c0 (4*firstTime P x+2)=
      cfg (A P).q v.i (2*v.h) (2*v.k) X Y (value P x) := by
    rw [show PCMSearchTwin.code (A P)=code (SourcePackedMachine.spec (source P)) from adapt_code _]
    change iterate (step .search (some (code (SourcePackedMachine.spec (source P)))) x)
      (cfg 0 0 0 0 E E []) _=_
    have he:initial .search (some (code (SourcePackedMachine.spec (source P)))) T=cfg 0 0 0 0 E E []:=initial_cfg _ T
    rw [←he]
    exact normal_cfg P x T hp
  obtain ⟨tA,htA,hRA⟩:=phase_link (serial P Q) (A P) 0 (ruleA P Q) x T 0 0 0 0 E E [] hE hE
    (4*firstTime P x+2) _ _ _ _ X Y _ hA (by omega)
  have hT1:2*v.h≤T:=by have:=hv.htime;omega
  have hT2:2*(v.m+1)≤T:=by have:=hv.mtime;omega
  have hT3:2*v.k≤T:=by have:=hv.ktime;omega
  have hT4:2*(v.n+1)≤T:=by have:=hv.ntime;omega
  have hrB:iterate (step .search (some (PCMSearchTwin.code B)) x)
      (cfg 0 v.i (2*v.h) (2*v.k) X Y (value P x)) (resetTime v.h v.m)=
        cfg B.q v.i 0 (2*v.k) Z Y (value P x) := by
    rw [show PCMSearchTwin.code B=code (SourcePackedReset.resetSpec false) from adapt_code _]
    exact reset_complete false x T v.m v.i v.h (2*v.k) v.f Y (value P x)
      hv.input hT1 hT2 hv.fgood hv.fsupport (packed_good _ _ _ hv.ggood _) (by dsimp [Y];rw [packed_length];omega)
  obtain ⟨tB,htB,hRB⟩:=phase_link (serial P Q) B (offB P) (ruleB P Q) x T 0 v.i (2*v.h) (2*v.k) X Y (value P x)
    hX hY _ _ _ _ _ _ _ _ hrB (by omega)
  have hrC:iterate (step .search (some (PCMSearchTwin.code C)) x)
      (cfg 0 v.i 0 (2*v.k) Z Y (value P x)) (resetTime v.k v.n)=
        cfg C.q v.i 0 0 Z Z (value P x) := by
    rw [show PCMSearchTwin.code C=code (SourcePackedReset.resetSpec true) from adapt_code _]
    exact reset_complete true x T v.n v.i v.k 0 v.g Z (value P x)
      hv.input hT3 hT4 hv.ggood hv.gsupport (packed_good _ _ _ (fun _=>by decide) _) (by dsimp [Z,originTape];rw [packed_length];omega)
  obtain ⟨tC,htC,hRC⟩:=phase_link (serial P Q) C (offC P) (ruleC P Q) x T 0 v.i 0 (2*v.k) Z Y (value P x)
    hZ hY _ _ _ _ _ _ _ _ hrC (by omega)
  have hrD:iterate (step .search (some (PCMSearchTwin.code D)) x)
      (cfg 0 v.i 0 0 Z Z (value P x)) (v.i+1)=cfg D.q 0 0 0 E E (value P x) := by
    rw [show PCMSearchTwin.code D=code rewindSpec from adapt_code _]
    exact rewind_complete x T v.i (value P x) hv.input
  obtain ⟨tD,htD,hRD⟩:=phase_link (serial P Q) D (offD P) (ruleD P Q) x T 0 v.i 0 0 Z Z (value P x)
    hZ hZ _ _ _ _ _ _ _ _ hrD (by omega)
  let u:=run (source Q) x (firstTime Q x)
  have hrE:iterate (step .search (some (PCMSearchTwin.code (A Q))) x)
      (cfg 0 0 0 0 E E (value P x)) (4*firstTime Q x+2)=
      cfg (A Q).q u.i (2*u.h) (2*u.k) (packed T u.m u.f) (packed T u.n u.g) (value P x++value Q x) := by
    rw [show PCMSearchTwin.code (A Q)=code (SourcePackedMachine.spec (source Q)) from adapt_code _]
    rw [show cfg 0 0 0 0 E E (value P x)=addPrefix (value P x) (cfg 0 0 0 0 E E []) by simp [addPrefix,cfg]]
    rw [prefix_run]
    have he:initial .search (some (code (SourcePackedMachine.spec (source Q)))) T=cfg 0 0 0 0 E E []:=initial_cfg _ T
    rw [←he,normal_cfg Q x T hq]
    rfl
  obtain ⟨tE,htE,hRE⟩:=phase_link (serial P Q) (A Q) (offE P) (ruleE P Q) x T 0 0 0 0 E E (value P x)
    hE hE _ _ _ _ _ _ _ _ hrE (by omega)
  have hb:=reset_bound v.h v.m (firstTime P x) hv.htime hv.mtime
  have hc:=reset_bound v.k v.n (firstTime P x) hv.ktime hv.ntime
  have hd:=hv.input
  have htime:tA+tB+tC+tD+tE≤16*firstTime P x+4*firstTime Q x+x.length+18:=by omega
  simp only [Nat.zero_add,Nat.add_zero] at hRA hRB hRC hRD hRE
  change iterate f c0 tA=cfg (offB P) v.i (2*v.h) (2*v.k) X Y (value P x) at hRA
  change iterate f (cfg (offB P) v.i (2*v.h) (2*v.k) X Y (value P x)) tB=cfg (offC P) v.i 0 (2*v.k) Z Y (value P x) at hRB
  change iterate f (cfg (offC P) v.i 0 (2*v.k) Z Y (value P x)) tC=cfg (offD P) v.i 0 0 Z Z (value P x) at hRC
  change iterate f (cfg (offD P) v.i 0 0 Z Z (value P x)) tD=cfg (offE P) 0 0 0 E E (value P x) at hRD
  change iterate f (cfg (offE P) 0 0 0 E E (value P x)) tE=cfg (q P Q) u.i (2*u.h) (2*u.k) (packed T u.m u.f) (packed T u.n u.g) (value P x++value Q x) at hRE
  have hrun:iterate f c0 (tA+tB+tC+tD+tE)=
      cfg (q P Q) u.i (2*u.h) (2*u.k) (packed T u.m u.f) (packed T u.n u.g) (value P x++value Q x) := by
    rw [iter_add,iter_add,iter_add,iter_add]
    change iterate f (iterate f (iterate f (iterate f (iterate f c0 tA) tB) tC) tD) tE=_
    rw [hRA,hRB,hRC,hRD,hRE]
  refine ⟨_,htime,?_⟩
  dsimp only
  rw [PCMSearchTwin.initial_cfg]
  exact ⟨congrArg Config.state hrun,congrArg Config.output hrun⟩

#print axioms packed_good_all
#print axioms blank_good
#print axioms packed_length
#print axioms serial_run
end ATG.PaperII.SourceSerialRun
