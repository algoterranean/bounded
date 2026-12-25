import PaperIISourcePackedRewindInput
/-! Exact actual source-terminal configuration before serial cleanup.
The final native flush preserves all physical cells and heads. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourcePackedFinalCfg
open PaperI.Native ATG.PaperII.FairProducer ATG.PaperII.SourceModel
open ATG.PaperII.SourceSearchTwin ATG.PaperII.SourcePackedCells ATG.PaperII.SourcePackedMachine
open ATG.PaperII.SourcePackedWhole ATG.PaperII.SourcePackedRun ATG.PaperII.SourcePackedTotal
abbrev Bits := PaperI.Native.Bits

theorem flush_cfg (P:Spec) (x:Bits) (T t:Nat) (v:V) (hv:Valid P x t v)
    (hT:2*t≤T) (hl:P.q≤v.s) :
    step .search (some (code (spec P))) x (phys P T v)=
      cfg (spec P).q v.i (2*v.h) (2*v.k) (packed T v.m v.f) (packed T v.n v.g) v.o := by
  unfold phys workCfg
  rw [Nat.min_eq_left hl,step_live (spec P) x _ _ _ _ _ _ _ (st_room P P.q 0 (by omega) (by decide))
    (packed_good _ _ _ hv.fgood _) (packed_good _ _ _ hv.ggood _)]
  rw [show (spec P).action (st P.q 0) (inputSymbol x v.i) ((packed T v.m v.f).getD (2*v.h) 0)
    ((packed T v.n v.g).getD (2*v.k) 0)=act P P.q 0 (inputSymbol x v.i)
      ((packed T v.m v.f).getD (2*v.h) 0) ((packed T v.n v.g).getD (2*v.k) 0) from
    action_decode P P.q 0 _ _ _ (by decide)]
  simp only [act,le_refl,and_self,if_true]
  have hh:2*v.h≤T:=by have:=hv.htime;omega
  have hk:2*v.k≤T:=by have:=hv.ktime;omega
  rw [preserve T v.m _ v.f hh,preserve T v.n _ v.g hk]
  simp [spec,moveInput,moveHead,Nat.min_eq_right hv.input,appendAction]

theorem normal_cfg (P:Routine) (x:Bits) (T:Nat) (ht:2*firstTime P x+2≤T) :
    let v:=run (source P) x (firstTime P x)
    iterate (step .search (some (code (spec (source P)))) x)
      (initial .search (some (code (spec (source P)))) T) (4*firstTime P x+2)=
        cfg (spec (source P)).q v.i (2*v.h) (2*v.k) (packed T v.m v.f) (packed T v.n v.g) (value P x) := by
  dsimp only
  rw [show 4*firstTime P x+2=(1+4*firstTime P x)+1 by omega,iterate,preflush P x T ht,
    flush_cfg _ _ _ (firstTime P x) _ (run_valid _ _ _) (by omega) (run_terminal P x).1,
    (run_terminal P x).2]

#print axioms flush_cfg
#print axioms normal_cfg
end ATG.PaperII.SourcePackedFinalCfg
