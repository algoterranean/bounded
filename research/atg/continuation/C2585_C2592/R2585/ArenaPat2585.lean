import ArenaVal2585
import EFNative2545
set_option linter.unusedSimpArgs false
namespace ATG.PAResearch.R2585
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2577 EFNative2545
open Arithmetic (feval beta push)
variable (A : Arithmetic) (P : ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "I" => expanded_induction A C0

noncomputable def nodeBool (a c i:A.α):Bool := by
  classical exact decide (beta E a c (A.succ i)=oneA A)

theorem nodeBool_true (a c i:A.α): nodeBool A P a c i=true ↔
    beta E a c (A.succ i)=oneA A:=by
  classical simp [nodeBool]

-- Native truth relation for one actual arena node with specified opcode.
theorem native_truth (G:ArenaTables A)(va vc K a c i:A.α)
    (hh:ArenaHist A P G va vc K a c)(hi:ltP A i K)
    (o:Nat)(ho:o<8)(he:opAt A P G i=numA A o):
    nodeBool A P a c i=true ↔
    match o with
    | 0=>False
    | 1=>True
    | 2=>beta E va vc (varAt A P G i)=oneA A
    | 3=>beta E a c (leftAt A P G i)≠oneA A
    | 4=>beta E a c (leftAt A P G i)=oneA A∨beta E a c (rightAt A P G i)=oneA A
    | 5=>beta E a c (leftAt A P G i)=oneA A∧beta E a c (rightAt A P G i)=oneA A
    | 6=>beta E a c (leftAt A P G i)≠oneA A∨beta E a c (rightAt A P G i)=oneA A
    | 7=> (beta E a c (leftAt A P G i)=oneA A↔beta E a c (rightAt A P G i)=oneA A)
    | _=>False := by
  rw [nodeBool_true,node_truth_iff A P G va vc K a c hh i hi]
  have hs:o=0∨o=1∨o=2∨o=3∨o=4∨o=5∨o=6∨o=7:=by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [he] <;> apply gatePred_native A P _ _ _ _ <;> decide

-- The relation is exactly the native finite schema matcher, stated over
-- arbitrary internal node indices. Child addresses are normalized +1 as
-- in the previous module; slot binding is unrestricted fixed arena node.
inductive PatMatch (G:ArenaTables A)(K:A.α)(env:Nat→A.α):Pat→A.α→Prop where
  | bot (i):ltP A i K→opAt A P G i=numA A 0→PatMatch G K env .bot i
  | top (i):ltP A i K→opAt A P G i=numA A 1→PatMatch G K env .top i
  | slot (j):PatMatch G K env (.slot j) (env j)
  | neg {p i j}:ltP A i K→opAt A P G i=numA A 3→leftAt A P G i=A.succ j→
      PatMatch G K env p j→PatMatch G K env (.neg p) i
  | disj {p q i j k}:ltP A i K→opAt A P G i=numA A 4→
      leftAt A P G i=A.succ j→rightAt A P G i=A.succ k→
      PatMatch G K env p j→PatMatch G K env q k→PatMatch G K env (.disj p q) i
  | conj {p q i j k}:ltP A i K→opAt A P G i=numA A 5→
      leftAt A P G i=A.succ j→rightAt A P G i=A.succ k→
      PatMatch G K env p j→PatMatch G K env q k→PatMatch G K env (.conj p q) i
  | imp {p q i j k}:ltP A i K→opAt A P G i=numA A 6→
      leftAt A P G i=A.succ j→rightAt A P G i=A.succ k→
      PatMatch G K env p j→PatMatch G K env q k→PatMatch G K env (.imp p q) i
  | iff {p q i j k}:ltP A i K→opAt A P G i=numA A 7→
      leftAt A P G i=A.succ j→rightAt A P G i=A.succ k→
      PatMatch G K env p j→PatMatch G K env q k→PatMatch G K env (.iff p q) i

theorem match_truth (G:ArenaTables A)(va vc K a c:A.α)(env:Nat→A.α)
    (hh:ArenaHist A P G va vc K a c){p:Pat}{i:A.α}
    (hm:PatMatch A P G K env p i):
    nodeBool A P a c i=pval (fun j=>nodeBool A P a c (env j)) p := by
  have Hbool : ∀ x y : Bool,(x=true↔y=true)→x=y := by
    intro x y h; cases x <;> cases y <;> simp_all
  induction hm with
  | bot i hi he =>
      apply Hbool
      simpa [pval] using native_truth A P G va vc K a c i hh hi 0 (by decide) he
  | top i hi he =>
      apply Hbool
      simpa [pval] using native_truth A P G va vc K a c i hh hi 1 (by decide) he
  | slot j => rfl
  | @neg p i j hi he hl hm ih =>
      apply Hbool
      simp only [pval,←ih]
      have h:=native_truth A P G va vc K a c i hh hi 3 (by decide) he
      simp only [hl] at h
      rw [h]
      simp only [ne_eq,←nodeBool_true A P]
      cases nodeBool A P a c j <;> simp
  | @disj p q i j k hi he hl hr hm hn ih ih' =>
      apply Hbool
      simp only [pval,←ih,←ih']
      have h:=native_truth A P G va vc K a c i hh hi 4 (by decide) he
      simp only [hl,hr] at h
      rw [h]
      simp only [ne_eq,←nodeBool_true A P]
      cases nodeBool A P a c j <;> cases nodeBool A P a c k <;> simp
  | @conj p q i j k hi he hl hr hm hn ih ih' =>
      apply Hbool
      simp only [pval,←ih,←ih']
      have h:=native_truth A P G va vc K a c i hh hi 5 (by decide) he
      simp only [hl,hr] at h
      rw [h]
      simp only [ne_eq,←nodeBool_true A P]
      cases nodeBool A P a c j <;> cases nodeBool A P a c k <;> simp
  | @imp p q i j k hi he hl hr hm hn ih ih' =>
      apply Hbool
      simp only [pval,←ih,←ih']
      have h:=native_truth A P G va vc K a c i hh hi 6 (by decide) he
      simp only [hl,hr] at h
      rw [h]
      simp only [ne_eq,←nodeBool_true A P]
      cases nodeBool A P a c j <;> cases nodeBool A P a c k <;> simp
  | @iff p q i j k hi he hl hr hm hn ih ih' =>
      apply Hbool
      simp only [pval,←ih,←ih']
      have h:=native_truth A P G va vc K a c i hh hi 7 (by decide) he
      simp only [hl,hr] at h
      rw [h]
      simp only [ne_eq,←nodeBool_true A P]
      cases nodeBool A P a c j <;> cases nodeBool A P a c k <;> simp

theorem all_native_rules_sound (G:ArenaTables A)(va vc K a c i:A.α)(env:Nat→A.α)
    (hh:ArenaHist A P G va vc K a c)(r:Nat)(hr:r<rules.size)
    (hcon:PatMatch A P G K env rules[r].2.2 i)
    (hp:∀p∈rules[r].2.1,∃j,PatMatch A P G K env p j ∧ nodeBool A P a c j=true):
    nodeBool A P a c i=true := by
  rw [match_truth A P G va vc K a c env hh hcon]
  apply rules_sound r hr
  intro p h
  obtain ⟨j,hm,hv⟩:=hp p h
  rwa [match_truth A P G va vc K a c env hh hm] at hv

#print axioms native_truth
#print axioms match_truth
#print axioms all_native_rules_sound
end ATG.PAResearch.R2585
