import PaperIISourcePackedRun
/-! Exact composed four-step simulated source transition, preserving
the actual two physical work tapes, their allocation frontiers,
input movement and emitted output. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourcePackedMacro
open PaperI.Native ATG.PaperII.FairProducer ATG.PaperII.SourceSearchTwin
open ATG.PaperII.SourcePackedCells ATG.PaperII.SourcePackedMachine ATG.PaperII.SourcePackedRun
abbrev Bits := PaperI.Native.Bits

theorem macro_step (P : Spec) (x : Bits) (T s i h k m n : Nat) (f g : Nat→Nat) (o : Bits)
    (hs:s<P.q) (hi:i≤x.length+1)
    (hh:2*h+2≤T) (hk:2*k+2≤T) (hm:h≤m+1) (hn:k≤n+1)
    (hf:∀ j,f j<3) (hg:∀ j,g j<3) :
    let r:=P.action s (inputSymbol x i) (f h) (g k)
    iterate (step .search (some (code (spec P))) x)
      (workCfg T s 0 i (2*h) (2*k) m n f g o) 4=
      workCfg T (stateDest P r) 0 (moveInput x.length i r.inputMove)
        (2*moveHead h r.workMove) (2*moveHead k r.workMove2)
        (max m h) (max n k) (upd f h r.write) (upd g k r.write2) (o++appendAction .search r.out) := by
  dsimp only
  let r:=P.action s (inputSymbol x i) (f h) (g k)
  obtain ⟨hd,hin,hf0,hm0,hg0,hm1,ho⟩:=P.legal s (inputSymbol x i) (f h) (g k) hs (inputSymbol_bound _ _) (hf h) (hg k)
  let a:=extraLeft r.workMove (orig h)
  let b:=extraLeft r.workMove2 (orig k)
  have ha:a≤1:=extra_le _ _
  have hb:b≤1:=extra_le _ _
  have hs':stateDest P r≤P.q:=Nat.min_le_left _ _
  have hi':moveInput x.length i r.inputMove≤x.length+1:=moveInput_bound _ _ _
  have hfa:=upd_lt f h r.write hf hf0
  have hgb:=upd_lt g k r.write2 hg hg0
  have h0:=move_room h r.workMove T hm0 hh
  have h1:=move_room k r.workMove2 T hm1 hk
  simp only [iterate]
  rw [phase0 P x T s i h k m n f g o hs hi hh hk hm hn hf hg,
    phase1 P x T s i h k (max m h) (max n k) f g o hs hh hk hf hg]
  change step .search (some (code (spec P))) x (step .search (some (code (spec P))) x
    (workCfg T (stateDest P r) (5+flags a b) (moveInput x.length i r.inputMove)
      (moveHead (2*h+1) (firstMove r.workMove)) (moveHead (2*k+1) (firstMove r.workMove2))
      (max m h) (max n k) (upd f h r.write) (upd g k r.write2) (o++appendAction .search r.out)))=_
  rw [phase2 P x T _ _ _ _ _ _ a b _ _ _ hs' hi' ha hb h0.1 h1.1 hfa hgb,
    phase3 P x T (stateDest P r) (moveInput x.length i r.inputMove)
      (moveHead (moveHead (2*h+1) (firstMove r.workMove)) (extraMove a))
      (moveHead (moveHead (2*k+1) (firstMove r.workMove2)) (extraMove b))
      (max m h) (max n k) a b (upd f h r.write) (upd g k r.write2) (o++appendAction .search r.out)
      hs' hi' ha hb h0.2 h1.2 hfa hgb]
  have he0:=move_macro h r.workMove hm0
  have he1:=move_macro k r.workMove2 hm1
  change moveHead (moveHead (moveHead (2*h+1) (firstMove r.workMove)) (extraMove a)) (extraMove a)=_ at he0
  change moveHead (moveHead (moveHead (2*k+1) (firstMove r.workMove2)) (extraMove b)) (extraMove b)=_ at he1
  rw [he0,he1]

/-- Both next virtual heads are in the allocated frontier or one
cell immediately beyond it, making subsequent first-time allocation
and an eventual physical right-boundary scan possible. -/
theorem frontier_next (h m a : Nat) (ha:a<3) : moveHead h a≤max m h+1 := by
  have := (moveHead_unit (h:=h) ha).1
  have := Nat.le_max_right m h
  omega

#print axioms macro_step
#print axioms frontier_next
end ATG.PaperII.SourcePackedMacro
