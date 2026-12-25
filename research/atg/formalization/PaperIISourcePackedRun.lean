import PaperIISourcePackedMachine
/-! Genuine four-step simulation of one source read/write/append,
including a source head at its origin and a newly allocated virtual
cell. The actual physical tape prefix remains contiguous. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourcePackedRun
open PaperI.Native ATG.PaperII.FairProducer ATG.PaperII.SourceSearchTwin
open ATG.PaperII.SourcePackedCells ATG.PaperII.SourcePackedMachine
abbrev Bits := PaperI.Native.Bits

def orig (h:Nat) := if h=0 then 1 else 0
def initialFlags (h k:Nat) := flags (orig h) (orig k)

def workCfg (T s p i h k m n : Nat) (f g : Nat→Nat) (o : Bits) : Config :=
  cfg (st s p) i h k (packed T m f) (packed T n g) o

theorem origin_start (P : Spec) (x : Bits) (T : Nat) :
    step .search (some (code (spec P))) x (initial .search (some (code (spec P))) T)=
      workCfg T 0 0 0 0 0 0 0 (fun _=>0) (fun _=>0) [] := by
  rw [initial_cfg,step_live (spec P) x 0 0 0 0 _ _ [] ((spec P).pos)
    (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])]
  change cfg (st 0 0) (moveInput x.length 0 1) (moveHead 0 1) (moveHead 0 1)
    ((List.replicate (T+1) 0).set 0 2) ((List.replicate (T+1) 0).set 0 2) []=_
  rw [blank_origin]
  rfl

theorem flags_bound (h k : Nat) : initialFlags h k≤3 := by
  unfold initialFlags flags orig
  split <;> split <;> omega

theorem phase0 (P : Spec) (x : Bits) (T s i h k m n : Nat) (f g : Nat→Nat) (o:Bits)
    (hs:s<P.q) (hi:i≤x.length+1)
    (hh:2*h+2≤T) (hk:2*k+2≤T) (hm:h≤m+1) (hn:k≤n+1)
    (hf:∀ j,f j<3) (hg:∀ j,g j<3) :
    step .search (some (code (spec P))) x (workCfg T s 0 i (2*h) (2*k) m n f g o)=
      workCfg T s (1+initialFlags h k) i (2*h+1) (2*k+1) (max m h) (max n k) f g o := by
  unfold workCfg
  rw [step_live (spec P) x _ _ _ _ _ _ _ (st_room P s 0 (by omega) (by decide))
    (packed_good _ _ _ hf _) (packed_good _ _ _ hg _),
    packed_header T m h f (by omega),packed_header T n k g (by omega)]
  rw [show (spec P).action (st s 0) (inputSymbol x i) (SourcePackedCells.header m h) (SourcePackedCells.header n k)=
      act P s 0 (inputSymbol x i) (SourcePackedCells.header m h) (SourcePackedCells.header n k) from
    action_decode P s 0 _ _ _ (by decide)]
  simp only [act,show ¬s≥P.q by omega,false_and,if_false,if_true]
  rw [header_fix,header_fix,header_origin,header_origin,allocate T m h f (by omega) hm,allocate T n k g (by omega) hn]
  simp [orig,initialFlags,moveInput,moveHead,Nat.min_eq_right hi,appendAction]

def leftFlags (r : Action) (h k : Nat) := flags (extraLeft r.workMove (orig h)) (extraLeft r.workMove2 (orig k))

theorem leftFlags_bound (r : Action) (h k : Nat) : leftFlags r h k≤3 := by
  unfold leftFlags flags
  have:=extra_le r.workMove (orig h)
  have:=extra_le r.workMove2 (orig k)
  omega

theorem phase1 (P : Spec) (x : Bits) (T s i h k m n : Nat) (f g : Nat→Nat) (o:Bits)
    (hs:s<P.q) (hh:2*h+2≤T) (hk:2*k+2≤T)
    (hf:∀ j,f j<3) (hg:∀ j,g j<3) :
    let r:=P.action s (inputSymbol x i) (f h) (g k)
    step .search (some (code (spec P))) x (workCfg T s (1+initialFlags h k) i (2*h+1) (2*k+1) m n f g o)=
      workCfg T (stateDest P r) (5+leftFlags r h k) (moveInput x.length i r.inputMove)
        (moveHead (2*h+1) (firstMove r.workMove)) (moveHead (2*k+1) (firstMove r.workMove2))
        m n (upd f h r.write) (upd g k r.write2) (o++appendAction .search r.out) := by
  dsimp only
  have hfl:=flags_bound h k
  unfold workCfg
  rw [step_live (spec P) x _ _ _ _ _ _ _ (st_room P s _ (by omega) (by omega))
    (packed_good _ _ _ hf _) (packed_good _ _ _ hg _),
    packed_data T m h f (by omega),packed_data T n k g (by omega)]
  rw [show (spec P).action (st s (1+initialFlags h k)) (inputSymbol x i) (f h) (g k)=
    act P s (1+initialFlags h k) (inputSymbol x i) (f h) (g k) from action_decode P s _ _ _ _ (by omega)]
  simp only [act,show ¬s≥P.q by omega,false_and,if_false,show ¬1+initialFlags h k=0 by omega,
    show 1+initialFlags h k≤4 by omega,if_true,hs]
  have ho (h:Nat):orig h≤1:=by unfold orig;split<;>decide
  have he:=flags_decode (orig h) (orig k) (ho h) (ho k)
  rw [show 1+initialFlags h k-1=flags (orig h) (orig k) by unfold initialFlags;omega,he.1,he.2,
    store T m h _ f (by omega),store T n k _ g (by omega)]
  rfl

theorem phase2 (P : Spec) (x : Bits) (T s i h k m n a b : Nat) (f g : Nat→Nat) (o:Bits)
    (hs:s≤P.q) (hi:i≤x.length+1) (ha:a≤1) (hb:b≤1)
    (hh:h≤T) (hk:k≤T) (hf:∀ j,f j<3) (hg:∀ j,g j<3) :
    step .search (some (code (spec P))) x (workCfg T s (5+flags a b) i h k m n f g o)=
      workCfg T s (9+flags a b) i (moveHead h (extraMove a)) (moveHead k (extraMove b)) m n f g o := by
  have hfl:flags a b≤3:=by unfold flags;omega
  unfold workCfg
  rw [step_live (spec P) x _ _ _ _ _ _ _ (st_room P s _ hs (by omega))
    (packed_good _ _ _ hf _) (packed_good _ _ _ hg _)]
  rw [show (spec P).action (st s (5+flags a b)) (inputSymbol x i) ((packed T m f).getD h 0) ((packed T n g).getD k 0)=
    act P s (5+flags a b) (inputSymbol x i) ((packed T m f).getD h 0) ((packed T n g).getD k 0) from
    action_decode P s _ _ _ _ (by omega)]
  simp only [act,and_false,show ¬(s≥P.q∧5+flags a b=0) by omega,if_false,show ¬5+flags a b=0 by omega,
    show ¬5+flags a b≤4 by omega,show 5+flags a b≤8 by omega,if_true]
  have he:=flags_decode a b ha hb
  rw [show 5+flags a b-5=flags a b by omega,he.1,he.2,preserve T m h f hh,preserve T n k g hk]
  simp [moveInput,moveHead,Nat.min_eq_right hi,appendAction]
  congr 1 <;> unfold st <;> omega

theorem phase3 (P : Spec) (x : Bits) (T s i h k m n a b : Nat) (f g : Nat→Nat) (o:Bits)
    (hs:s≤P.q) (hi:i≤x.length+1) (ha:a≤1) (hb:b≤1)
    (hh:h≤T) (hk:k≤T) (hf:∀ j,f j<3) (hg:∀ j,g j<3) :
    step .search (some (code (spec P))) x (workCfg T s (9+flags a b) i h k m n f g o)=
      workCfg T s 0 i (moveHead h (extraMove a)) (moveHead k (extraMove b)) m n f g o := by
  have hfl:flags a b≤3:=by unfold flags;omega
  unfold workCfg
  rw [step_live (spec P) x _ _ _ _ _ _ _ (st_room P s _ hs (by omega))
    (packed_good _ _ _ hf _) (packed_good _ _ _ hg _)]
  rw [show (spec P).action (st s (9+flags a b)) (inputSymbol x i) ((packed T m f).getD h 0) ((packed T n g).getD k 0)=
    act P s (9+flags a b) (inputSymbol x i) ((packed T m f).getD h 0) ((packed T n g).getD k 0) from
    action_decode P s _ _ _ _ (by omega)]
  simp only [act,and_false,show ¬(s≥P.q∧9+flags a b=0) by omega,if_false,show ¬9+flags a b=0 by omega,
    show ¬9+flags a b≤4 by omega,show ¬9+flags a b≤8 by omega]
  have he:=flags_decode a b ha hb
  rw [show 9+flags a b-9=flags a b by omega,he.1,he.2,preserve T m h f hh,preserve T n k g hk]
  simp [moveInput,moveHead,Nat.min_eq_right hi,appendAction]

#print axioms origin_start
#print axioms flags_bound
#print axioms phase0
#print axioms leftFlags_bound
#print axioms phase1
#print axioms phase2
#print axioms phase3
end ATG.PaperII.SourcePackedRun
