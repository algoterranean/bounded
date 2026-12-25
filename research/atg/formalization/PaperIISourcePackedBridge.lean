import PaperIISourcePackedMacro
/-! The physical macro agrees with the actual original native
row execution, not just a separate abstract state update. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace ATG.PaperII.SourcePackedBridge
open PaperI.Native ATG.PaperII.FairProducer ATG.PaperII.Loader ATG.PaperII.KeyMove
open ATG.PaperII.SourceSearchTwin ATG.PaperII.SourcePackedCells ATG.PaperII.SourcePackedMachine
open ATG.PaperII.SourcePackedRun ATG.PaperII.SourcePackedMacro
abbrev Bits := PaperI.Native.Bits

def project (P:Spec) (m n:Nat) (c:Config) (f g:Nat→Nat) (T:Nat) : Config :=
  workCfg T (min P.q c.state) 0 c.inputHead (2*c.workHeads.getD 0 0) (2*c.workHeads.getD 1 0) m n f g c.output

theorem ordinary_step (P : Spec) (x : Bits) (H s i h k : Nat) (f g : Nat→Nat) (o : Bits)
    (hs:s<P.q) (hh:h≤H) (hk:k≤H) (hf:∀ j,f j<3) (hg:∀ j,g j<3) :
    let r:=P.action s (inputSymbol x i) (f h) (g k)
    step .search (some (code P)) x (cfg s i h k (tab H f) (tab H g) o)=
      cfg r.dest (moveInput x.length i r.inputMove) (moveHead h r.workMove) (moveHead k r.workMove2)
        (tab H (SourcePackedCells.upd f h r.write)) (tab H (SourcePackedCells.upd g k r.write2))
        (o++appendAction .search r.out) := by
  have h1:(tab H f).getD h 0<3:=by rw [tab_get H f h hh];exact hf _
  have h2:(tab H g).getD k 0<3:=by rw [tab_get H g k hk];exact hg _
  rw [step_live P x s i h k _ _ o hs h1 h2,tab_get H f h hh,tab_get H g k hk]
  dsimp only
  rw [tab_set H f h _ hh,tab_set H g k _ hk]
  rfl

theorem actual_macro (P : Spec) (x : Bits) (H T s i h k m n : Nat) (f g : Nat→Nat) (o : Bits)
    (hs:s<P.q) (hi:i≤x.length+1) (hh:h≤H) (hk:k≤H)
    (hhT:2*h+2≤T) (hkT:2*k+2≤T) (hm:h≤m+1) (hn:k≤n+1)
    (hf:∀ j,f j<3) (hg:∀ j,g j<3) :
    let r:=P.action s (inputSymbol x i) (f h) (g k)
    iterate (step .search (some (code (spec P))) x)
      (project P m n (cfg s i h k (tab H f) (tab H g) o) f g T) 4=
    project P (max m h) (max n k)
      (step .search (some (code P)) x (cfg s i h k (tab H f) (tab H g) o))
      (SourcePackedCells.upd f h r.write) (SourcePackedCells.upd g k r.write2) T := by
  dsimp only
  rw [ordinary_step P x H s i h k f g o hs hh hk hf hg]
  have he:project P m n (cfg s i h k (tab H f) (tab H g) o) f g T=
    workCfg T s 0 i (2*h) (2*k) m n f g o:=by
      simp [project,SourceSearchTwin.cfg,Nat.min_eq_right (Nat.le_of_lt hs)]
  rw [he,macro_step P x T s i h k m n f g o hs hi hhT hkT hm hn hf hg]
  rfl

theorem literal_source_macro (C:Code) (hc:Legal .search C) (x : Bits)
    (H T s i h k m n : Nat) (f g : Nat→Nat) (o : Bits)
    (hs:s<C.q) (hi:i≤x.length+1) (hh:h≤H) (hk:k≤H)
    (hhT:2*h+2≤T) (hkT:2*k+2≤T) (hm:h≤m+1) (hn:k≤n+1)
    (hf:∀ j,f j<3) (hg:∀ j,g j<3) :
    let P:=decode C hc
    let r:=P.action s (inputSymbol x i) (f h) (g k)
    iterate (step .search (some (code (spec P))) x)
      (project P m n (cfg s i h k (tab H f) (tab H g) o) f g T) 4=
    project P (max m h) (max n k)
      (step .search (some C) x (cfg s i h k (tab H f) (tab H g) o))
      (SourcePackedCells.upd f h r.write) (SourcePackedCells.upd g k r.write2) T := by
  dsimp only
  -- keep the particular parsed source code, not a resurrected alternative run
  have he:=actual_macro (decode C hc) x H T s i h k m n f g o hs hi hh hk hhT hkT hm hn hf hg
  simpa only [code_decode C hc] using he

#print axioms ordinary_step
#print axioms actual_macro
#print axioms literal_source_macro
end ATG.PaperII.SourcePackedBridge
