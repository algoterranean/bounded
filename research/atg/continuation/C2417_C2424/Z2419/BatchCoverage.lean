import BatchResidual
namespace ATG.PaperII.BatchModel
open ATG.PaperII

structure Row where
  raw : Raw
  bit : Bool
  witness : Raw

structure Pack where
  rows : List Row
  receipt : Raw

def negativeRaws (p : Pack) : List Raw :=
  (p.rows.filter (fun r => !r.bit)).map Row.raw

/-- Exact raw-input literal roster and checked mask certificates. Empty
negative residual is deliberately not sent to the safety checker. -/
def ValidPack (R : Checker) (m : Nat) (L : List Raw) (p : Pack) : Prop :=
  p.rows.map Row.raw = L ∧
  (∀ r ∈ p.rows, (RawParser.parse r.raw).isSome = true) ∧
  (∀ r ∈ p.rows, r.bit = true → val r.raw r.witness = true) ∧
  (negativeRaws p ≠ [] → R m (residual (negativeRaws p)) p.receipt = true)

/-- This proof does not assume ambient SAT truth of a declared NO row. -/
theorem neg_mem (p : Pack) (r : Row) (hr : r ∈ p.rows) (hb : r.bit = false) :
    r.raw ∈ negativeRaws p := by
  apply List.mem_map.mpr
  exact ⟨r, List.mem_filter.mpr ⟨hr,by simp [hb]⟩, rfl⟩

theorem mem_index {α : Type} (L : List α) (a : α) (h : a ∈ L) :
    ∃ j : Nat, L[j]? = some a := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    rcases List.mem_cons.mp h with he | hm
    · exact ⟨0,by simp [he]⟩
    · obtain ⟨j,hj⟩:=ih hm
      exact ⟨j+1,by simpa using hj⟩

def rawIndex (L : List Raw) (F : Raw) : Nat :=
  match L with
  | [] => 0
  | G::rest => if F = G then 0 else 1 + rawIndex rest F

theorem rawIndex_correct (L : List Raw) (F : Raw) (h : F ∈ L) :
    L[rawIndex L F]? = some F := by
  induction L with
  | nil => simp at h
  | cons G L ih =>
    by_cases he : F = G
    · simp [rawIndex,he]
    · have hm : F ∈ L := (List.mem_cons.mp h).resolve_left he
      rw [rawIndex,if_neg he, Nat.add_comm]
      exact ih hm

def liftPack (p : Pack) (F W : Raw) : Raw :=
  liftResidual (negativeRaws p) (rawIndex (negativeRaws p) F) W

theorem negative_conflict (R : Checker) (m : Nat) (L : List Raw) (p : Pack)
    (hp : ValidPack R m L p) (r : Row) (hr : r ∈ p.rows)
    (hb : r.bit = false) (hw : val r.raw w = true) :
    R m (residual (negativeRaws p)) p.receipt = true ∧
      val (residual (negativeRaws p)) (liftPack p r.raw w) = true := by
  have hm:=neg_mem p r hr hb
  have he : negativeRaws p ≠ [] := by
    intro hn; rw [hn] at hm; contradiction
  exact ⟨hp.2.2.2 he,lift_residual _ _ _ _ (rawIndex_correct _ _ hm) hw⟩

def HullSAT (U : Large Nat) (recipes : Nat → Recipe Raw) (F : Nat → Raw) : Prop :=
  ∃ W, Rep U recipes W ∧ U.mem (fun m => val (F m) (W m) = true)

/-- These are explicit program-closure goals for the selected
pack representatives, not an assumption that certificates are true. -/
structure PackClosure (U : Large Nat) (recipes : Nat → Recipe Raw)
    (p : Nat → Pack) (r : Nat → Row) : Prop where
  witness : Rep U recipes (fun m => (r m).witness)
  residual : Rep U recipes (fun m => residual (negativeRaws (p m)))
  receipt : Rep U recipes (fun m => (p m).receipt)
  lift : ∀ W, Rep U recipes W →
    Rep U recipes (fun m => liftPack (p m) (r m).raw (W m))

theorem mask_correct (R : Checker) (recipes : Nat → Recipe Raw)
    (h : Nat → Nat → Raw) (safe : GlobalSafety R h)
    (closed : SearchClosure R recipes h) (U : Large Nat) (uu : Unbounded U)
    (L : Nat → List Raw) (p : Nat → Pack) (r : Nat → Row)
    (cl : PackClosure U recipes p r)
    (hp : U.mem (fun m => ValidPack R m (L m) (p m)))
    (hr : U.mem (fun m => r m ∈ (p m).rows)) :
    HullSAT U recipes (fun m => (r m).raw) ↔ U.mem (fun m => (r m).bit = true) := by
  constructor
  · rintro ⟨W,rW,hW⟩
    have hsplit : U.mem (fun m => (r m).bit = true ∨ ¬ (r m).bit = true) :=
      U.mono (fun m _ => Classical.em _) U.whole
    rcases U.split hsplit with hb | hb
    · exact hb
    · exfalso
      have hall := U.inter (U.inter hp hr) (U.inter hb hW)
      have hc : U.mem (fun m=> R m (residual (negativeRaws (p m))) (p m).receipt = true) := U.mono
        (fun m hm => (negative_conflict R m (L m) (p m) hm.1.1 (r m) hm.1.2
          (by cases hb0 : (r m).bit <;> simp_all) hm.2.2).1) hall
      have hv : U.mem (fun m=> val (residual (negativeRaws (p m))) (liftPack (p m) (r m).raw (W m)) = true) := U.mono
        (fun m hm => (negative_conflict R m (L m) (p m) hm.1.1 (r m) hm.1.2
          (by cases hb0 : (r m).bit <;> simp_all) hm.2.2).2) hall
      exact represented_safety R recipes h safe closed U uu _ _ _ cl.residual cl.receipt (cl.lift W rW) hc hv
  · intro hb
    refine ⟨_,cl.witness,?_⟩
    exact U.mono (fun m hm => hm.1.1.2.2.1 _ hm.1.2 hm.2) (U.inter (U.inter hp hr) hb)

#print axioms neg_mem
#print axioms rawIndex_correct
#print axioms negative_conflict
#print axioms mask_correct
end ATG.PaperII.BatchModel
