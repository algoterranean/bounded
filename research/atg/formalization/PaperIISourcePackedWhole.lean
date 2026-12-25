import PaperIISourcePackedCleanupCells
/-! Whole chronological simulation of the actual original search
routine using only its same two physical work tapes. Allocation
frontiers and mathematical function tails are proof annotations;
no program can inspect them. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourcePackedWhole
open PaperI.Native ATG.PaperII.FairProducer ATG.PaperII.Loader
open ATG.PaperII.SourceSearchTwin ATG.PaperII.SourcePackedCells ATG.PaperII.SourcePackedMachine
open ATG.PaperII.SourcePackedRun ATG.PaperII.SourcePackedMacro ATG.PaperII.SourcePackedBridge
open ATG.PaperII.SourcePackedCleanupCells
open ATG.PaperII.KeyMove (tab tab_get blank_tab)
abbrev Bits := PaperI.Native.Bits

structure V where
  s : Nat
  i : Nat
  h : Nat
  k : Nat
  m : Nat
  n : Nat
  f : Nat→Nat
  g : Nat→Nat
  o : Bits

def zero : V := ⟨0,0,0,0,0,0,fun _=>0,fun _=>0,[]⟩
def next (P:Spec) (x:Bits) (v:V) : V :=
  if v.s<P.q then
    let a:=P.action v.s (inputSymbol x v.i) (v.f v.h) (v.g v.k)
    ⟨a.dest,moveInput x.length v.i a.inputMove,moveHead v.h a.workMove,moveHead v.k a.workMove2,
      max v.m v.h,max v.n v.k,upd v.f v.h a.write,upd v.g v.k a.write2,v.o++appendAction .search a.out⟩
  else v

def run (P:Spec) (x:Bits) : Nat→V
  | 0=>zero
  | t+1=>next P x (run P x t)

def src (H:Nat) (v:V) : Config := cfg v.s v.i v.h v.k (tab H v.f) (tab H v.g) v.o
def phys (P:Spec) (T:Nat) (v:V) : Config :=
  workCfg T (min P.q v.s) 0 v.i (2*v.h) (2*v.k) v.m v.n v.f v.g v.o

structure Valid (P:Spec) (x:Bits) (t:Nat) (v:V) : Prop where
  state : v.s≤P.q+1
  input : v.i≤x.length+1
  htime : v.h≤t
  ktime : v.k≤t
  mtime : v.m≤t
  ntime : v.n≤t
  hfront : v.h≤v.m+1
  kfront : v.k≤v.n+1
  fgood : ∀ j,v.f j<3
  ggood : ∀ j,v.g j<3
  fsupport : supported v.m v.f
  gsupport : supported v.n v.g
  out : v.o.length≤t

theorem zero_valid (P:Spec) (x:Bits) : Valid P x 0 zero := by
  constructor <;> simp [zero,supported]

theorem next_valid (P:Spec) (x:Bits) (t:Nat) (v:V) (hv:Valid P x t v) :
    Valid P x (t+1) (next P x v) := by
  unfold next
  split
  · rename_i hs
    let r:=P.action v.s (inputSymbol x v.i) (v.f v.h) (v.g v.k)
    obtain ⟨hd,hi,hf,hm,hg,hk,ho⟩:=P.legal v.s _ _ _ hs (inputSymbol_bound _ _) (hv.fgood _) (hv.ggood _)
    have h1:moveHead v.h r.workMove≤v.h+1:=(moveHead_unit hm).1
    have h2:moveHead v.k r.workMove2≤v.k+1:=(moveHead_unit hk).1
    refine ⟨hd,moveInput_bound _ _ _,?_,?_,?_,?_,
      frontier_next _ _ _ hm,frontier_next _ _ _ hk,
      upd_lt _ _ _ hv.fgood hf,upd_lt _ _ _ hv.ggood hg,
      supported_write _ _ _ _ hv.fsupport,supported_write _ _ _ _ hv.gsupport,?_⟩
    · exact Nat.le_trans h1 (by have:=hv.htime;omega)
    · exact Nat.le_trans h2 (by have:=hv.ktime;omega)
    · exact Nat.max_le.mpr ⟨Nat.le_trans hv.mtime (Nat.le_succ _),Nat.le_trans hv.htime (Nat.le_succ _)⟩
    · exact Nat.max_le.mpr ⟨Nat.le_trans hv.ntime (Nat.le_succ _),Nat.le_trans hv.ktime (Nat.le_succ _)⟩
    · change (v.o++appendAction .search r.out).length≤t+1
      rw [List.length_append]
      have := hv.out
      have := appendAction_length .search r.out
      omega
  · exact ⟨hv.state,hv.input,Nat.le_trans hv.htime (Nat.le_succ _),Nat.le_trans hv.ktime (Nat.le_succ _),
      Nat.le_trans hv.mtime (Nat.le_succ _),Nat.le_trans hv.ntime (Nat.le_succ _),hv.hfront,hv.kfront,
      hv.fgood,hv.ggood,hv.fsupport,hv.gsupport,Nat.le_trans hv.out (Nat.le_succ _)⟩

theorem run_valid (P:Spec) (x:Bits) (t:Nat) : Valid P x t (run P x t) := by
  induction t with
  | zero=>exact zero_valid P x
  | succ t ih=>exact next_valid P x t _ ih

theorem src_origin (P:Spec) (H:Nat) : src H zero=initial .search (some (code P)) H := by
  rw [initial_cfg]
  simp [src,zero,blank_tab]

theorem src_step (P:Spec) (x:Bits) (H t:Nat) (v:V) (hv:Valid P x t v) (ht:t≤H) :
    src H (next P x v)=step .search (some (code P)) x (src H v) := by
  unfold next
  split
  · rename_i hs
    unfold src
    rw [ordinary_step P x H v.s v.i v.h v.k v.f v.g v.o hs (hv.htime.trans ht)
      (hv.ktime.trans ht) hv.fgood hv.ggood]
  · rename_i hs
    have h: (code P).q≤(src H v).state:=by exact Nat.le_of_not_gt hs
    rw [terminal_frozen h]

theorem src_run (P:Spec) (x:Bits) (H t:Nat) (ht:t≤H) :
    src H (run P x t)=iterate (step .search (some (code P)) x) (initial .search (some (code P)) H) t := by
  induction t with
  | zero=>exact src_origin P H
  | succ t ih=>
    rw [run,src_step P x H t _ (run_valid P x t) (by omega),ih (by omega),iterate]

theorem phys_origin (P:Spec) (x:Bits) (T:Nat) :
    iterate (step .search (some (code (spec P))) x) (initial .search (some (code (spec P))) T) 1=phys P T zero := by
  rw [show (1:Nat)=0+1 by rfl,iterate]
  simpa [iterate,phys,zero] using origin_start P x T

theorem phys_step (P:Spec) (x:Bits) (T t:Nat) (v:V)
    (hv:Valid P x t v) (hl:v.s<P.q) (ht:2*t+2≤T) :
    iterate (step .search (some (code (spec P))) x) (phys P T v) 4=phys P T (next P x v) := by
  unfold phys next
  rw [if_pos hl,Nat.min_eq_right (Nat.le_of_lt hl)]
  have hh:2*v.h+2≤T:=by have:=hv.htime;omega
  have hk:2*v.k+2≤T:=by have:=hv.ktime;omega
  exact macro_step P x T v.s v.i v.h v.k v.m v.n v.f v.g v.o hl hv.input hh hk hv.hfront hv.kfront hv.fgood hv.ggood

theorem iter_add (f:Config→Config) (c:Config) (a b:Nat) :
    iterate f c (a+b)=iterate f (iterate f c a) b := by
  induction b with
  | zero=>rfl
  | succ b ih=>rw [show a+(b+1)=a+b+1 by omega,iterate,ih,iterate]

theorem phys_run (P:Spec) (x:Bits) (T t:Nat) (ht:2*t+2≤T)
    (hl:∀ j<t,(run P x j).s<P.q) :
    iterate (step .search (some (code (spec P))) x) (initial .search (some (code (spec P))) T) (1+4*t)=
      phys P T (run P x t) := by
  induction t with
  | zero=>exact phys_origin P x T
  | succ t ih=>
    rw [show 1+4*(t+1)=(1+4*t)+4 by omega,iter_add,
      ih (by omega) (fun j hj=>hl j (by omega)),phys_step P x T t _ (run_valid P x t) (hl t (by omega)) (by omega)]
    rfl

theorem flush (P:Spec) (x:Bits) (T:Nat) (v:V) (hv:Valid P x T v) (hl:P.q≤v.s) :
    (step .search (some (code (spec P))) x (phys P T v)).state=(spec P).q ∧
    (step .search (some (code (spec P))) x (phys P T v)).output=v.o := by
  unfold phys workCfg
  rw [Nat.min_eq_left hl,step_live (spec P) x _ _ _ _ _ _ _ (st_room P P.q 0 (by omega) (by decide))
    (packed_good _ _ _ hv.fgood _) (packed_good _ _ _ hv.ggood _)]
  rw [show (spec P).action (st P.q 0) (inputSymbol x v.i) ((packed T v.m v.f).getD (2*v.h) 0)
      ((packed T v.n v.g).getD (2*v.k) 0)=act P P.q 0 (inputSymbol x v.i)
        ((packed T v.m v.f).getD (2*v.h) 0) ((packed T v.n v.g).getD (2*v.k) 0) from
      action_decode P P.q 0 _ _ _ (by decide)]
  simp [act,spec,cfg,appendAction]

#print axioms zero_valid
#print axioms next_valid
#print axioms run_valid
#print axioms src_origin
#print axioms src_step
#print axioms src_run
#print axioms phys_origin
#print axioms phys_step
#print axioms iter_add
#print axioms phys_run
#print axioms flush
end ATG.PaperII.SourcePackedWhole
