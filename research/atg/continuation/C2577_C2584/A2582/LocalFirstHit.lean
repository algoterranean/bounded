import Std
namespace ATG.LocalFirstHit2582
abbrev Word := List Bool
structure Row where
  bit : Bool
  witness : Word

def firstHit (stage : Nat → Option Row) : List Nat → Option (Nat × Row)
  | [] => none
  | k::ks => match stage k with
      | some r => some (k,r)
      | none => firstHit stage ks

theorem firstHit_extends (stage : Nat → Option Row) (p q : List Nat) (j : Nat) (r : Row)
    (h : firstHit stage p = some (j,r)) :
    firstHit stage (p ++ q) = some (j,r) := by
  induction p with
  | nil => simp [firstHit] at h
  | cons k ks ih =>
    cases he : stage k with
    | none => simp [firstHit,he] at h ⊢; exact ih h
    | some v => simpa [firstHit,he] using h

theorem firstHit_observed (stage : Nat → Option Row) (p : List Nat) (j : Nat) (r : Row)
    (h : firstHit stage p = some (j,r)) :
    j ∈ p ∧ stage j = some r := by
  induction p with
  | nil => simp [firstHit] at h
  | cons k ks ih =>
    cases he : stage k with
    | none =>
      have hh := ih (by simpa [firstHit,he] using h)
      exact ⟨List.mem_cons_of_mem _ hh.1,hh.2⟩
    | some v =>
      have hh : k=j ∧ v=r := by simpa [firstHit,he] using h
      rcases hh with ⟨rfl,rfl⟩
      exact ⟨by simp,he⟩

theorem firstHit_exists (stage : Nat → Option Row) (p : List Nat) (j : Nat) (r : Row)
    (hj : j ∈ p) (h : stage j = some r) :
    ∃ k s, firstHit stage p = some (k,s) := by
  induction p with
  | nil => simp at hj
  | cons k ks ih =>
    cases he : stage k with
    | some s => exact ⟨k,s,by simp [firstHit,he]⟩
    | none =>
      rcases List.mem_cons.mp hj with rfl | ht
      · simp [he] at h
      · obtain ⟨u,v,hv⟩ := ih ht
        exact ⟨u,v,by simpa [firstHit,he] using hv⟩

structure Large where
  mem : (Nat → Prop) → Prop
  all : ∀ S, (∀ m, S m) → mem S
  mono : ∀ {S T}, mem S → (∀ m, S m → T m) → mem T
  inter : ∀ {S T}, mem S → mem T → mem (fun m => S m ∧ T m)
  split : ∀ {S T}, mem (fun m => S m ∨ T m) → mem S ∨ mem T
  proper : ¬ mem (fun _ => False)

theorem finite_pick (U : Large) (p : List Nat) (P : Nat → Nat → Prop)
    (h : U.mem (fun m => ∃ j ∈ p, P j m)) :
    ∃ j ∈ p, U.mem (P j) := by
  induction p with
  | nil =>
    exact False.elim (U.proper (U.mono h (by simp)))
  | cons a p ih =>
    have hs : U.mem (fun m => P a m ∨ ∃ j∈p, P j m) :=
      U.mono h (fun m ⟨j,hj,hp⟩ => by
        rcases List.mem_cons.mp hj with rfl | ht
        · exact Or.inl hp
        · exact Or.inr ⟨j,ht,hp⟩)
    rcases U.split hs with ha | ht
    · exact ⟨a,by simp,ha⟩
    · obtain ⟨j,hj,hjU⟩ := ih ht
      exact ⟨j,List.mem_cons_of_mem _ hj,hjU⟩

variable (Q W : Nat → Nat → List Word)
variable (stage : Nat → Word → Nat → Option Row)
variable (val : Word → Word → Bool)

def covered (i : Nat) (p : List Nat) (m : Nat) : Prop :=
  ∀ F ∈ Q i m, ∃ j r, firstHit (stage m F) p = some (j,r)

def safePrefix (i h : Nat) (p : List Nat) (m : Nat) : Prop :=
  ∀ F ∈ Q i m, ∀ A ∈ W h m, ∀ j r,
    firstHit (stage m F) p = some (j,r) → r.bit = false → val F A = false

def represented (U : Large) (menu : Nat → Nat → List Word) (F : Nat → Word) : Prop :=
  ∃ i, U.mem (fun m => F m ∈ menu i m)

def sats (U : Large) (F : Nat → Word) : Prop :=
  ∃ A, represented U W A ∧ U.mem (fun m => val (F m) (A m) = true)

theorem covered_fixed_stage (U : Large)
    (F : Nat → Word) (i : Nat) (p : List Nat)
    (rep : U.mem (fun m => F m ∈ Q i m))
    (cov : U.mem (covered Q stage i p)) :
    ∃ j ∈ p, U.mem (fun m => ∃ r, firstHit (stage m (F m)) p = some (j,r)) := by
  apply finite_pick U p
  apply U.mono (U.inter rep cov)
  intro m hm
  obtain ⟨j,r,hr⟩ := hm.2 _ hm.1
  exact ⟨j,(firstHit_observed _ _ _ _ hr).1,r,hr⟩

theorem first_negative_safe (U : Large) (F : Nat → Word) (i : Nat) (p : List Nat)
    (rep : U.mem (fun m => F m ∈ Q i m))
    (safe : ∀ h, U.mem (safePrefix Q W stage val i h p))
    (neg : U.mem (fun m => ∃ j r, firstHit (stage m (F m)) p = some (j,r) ∧ r.bit=false)) :
    ¬ sats W val U F := by
  rintro ⟨A,⟨h,ha⟩,hv⟩
  have h := U.inter (U.inter (U.inter (U.inter rep ha) (safe h)) neg) hv
  apply U.proper
  apply U.mono h
  intro m hm
  obtain ⟨⟨⟨⟨hf,hw⟩,hs⟩,⟨j,r,hr,hb⟩⟩,hv⟩ := hm
  rw [hs _ hf _ hw j r hr hb] at hv
  contradiction

theorem relaxed_stage_truth (U : Large) (F : Nat → Word) (i : Nat)
    (p : List Nat) (v : Bool)
    (rep : U.mem (fun m => F m ∈ Q i m))
    (safe : ∀ h, U.mem (safePrefix Q W stage val i h p))
    (hit : U.mem (fun m => ∃ j r, firstHit (stage m (F m)) p = some (j,r) ∧ r.bit=v))
    (positive : v=true → sats W val U F) :
    v=true ↔ sats W val U F := by
  constructor
  · exact positive
  · intro hs
    cases v with
    | true => rfl
    | false => exact False.elim ((first_negative_safe Q W stage val U F i p rep safe hit) hs)

#print axioms firstHit_extends
#print axioms firstHit_observed
#print axioms firstHit_exists
#print axioms finite_pick
#print axioms covered_fixed_stage
#print axioms first_negative_safe
#print axioms relaxed_stage_truth
end ATG.LocalFirstHit2582
