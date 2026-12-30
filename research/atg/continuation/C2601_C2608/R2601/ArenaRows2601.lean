import WireNat2601
import ArenaVal2585
namespace ATG.PAResearch.R2601
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585
open Arithmetic (beta)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0

-- The actual arena wire parser's arity branch for opcodes 0..7.
-- Child address normalization is +1; zero is the dummy slot.
-- This is the arity/reference fragment, deliberately not the hash uniqueness
-- or paid expanded size/maxvar checker.
def ArenaRow (w b i u r op l rr v:A.α):Prop :=
  ∃p,NatField A P w b u op p ∧
   (((op=numA A 0∨op=numA A 1)∧l=A.zero∧rr=A.zero∧v=A.zero∧r=p)∨
    (op=numA A 2∧NatField A P w b p v r∧v≠A.zero∧l=A.zero∧rr=A.zero)∨
    (op=numA A 3∧∃j,NatField A P w b p j r∧ltP A j i∧l=A.succ j∧rr=A.zero∧v=A.zero)∨
    ((op=numA A 4∨op=numA A 5∨op=numA A 6∨op=numA A 7)∧
      ∃q j k,NatField A P w b p j q∧NatField A P w b q k r∧
        ltP A j i∧ltP A k i∧l=A.succ j∧rr=A.succ k∧v=A.zero))

theorem arenaRow_normalized_bounds (w b i u r op l rr v:A.α)
    (h:ArenaRow A P w b i u r op l rr v):leP A l i∧leP A rr i:=by
  obtain ⟨p,hp,hc⟩:=h
  rcases hc with ⟨ho,rfl,rfl,rfl,rfl⟩|⟨ho,hv,hn,rfl,rfl⟩|⟨ho,j,hj,hlt,rfl,rfl,rfl⟩|⟨ho,q,j,k,hj,hk,hjl,hkl,rfl,rfl,rfl⟩
  · exact ⟨zero_le A C0 _,zero_le A C0 _⟩
  · exact ⟨zero_le A C0 _,zero_le A C0 _⟩
  · exact ⟨(succ_le_lt A C0 _ _).mpr hlt,zero_le A C0 _⟩
  · exact ⟨(succ_le_lt A C0 _ _).mpr hjl,(succ_le_lt A C0 _ _).mpr hkl⟩

theorem arenaRow_paid (w b i u r op l rr v:A.α)
    (h:ArenaRow A P w b i u r op l rr v):ltP A u r∧leP A r b:=by
  obtain ⟨p,hp,hc⟩:=h
  obtain ⟨hup,hpb⟩:=field_cursor_advance A P _ _ _ _ _ hp
  rcases hc with ⟨ho,hl,hr,hv,rfl⟩|⟨ho,hv,hn,hl,hr⟩|⟨ho,j,hj,hlt,hl,hr,hv⟩|⟨ho,q,j,k,hj,hk,hjl,hkl,hl,hr,hv⟩
  · exact ⟨hup,hpb⟩
  · obtain ⟨hpr,hrb⟩:=field_cursor_advance A P _ _ _ _ _ hv
    exact ⟨lt_trans A C0 _ _ _ hup hpr,hrb⟩
  · obtain ⟨hpr,hrb⟩:=field_cursor_advance A P _ _ _ _ _ hj
    exact ⟨lt_trans A C0 _ _ _ hup hpr,hrb⟩
  · obtain ⟨hpq,hqb⟩:=field_cursor_advance A P _ _ _ _ _ hj
    obtain ⟨hqr,hrb⟩:=field_cursor_advance A P _ _ _ _ _ hk
    exact ⟨lt_trans A C0 _ _ _ (lt_trans A C0 _ _ _ hup hpq) hqr,hrb⟩

-- Given per-row native wire extraction at an internal index, the actual R2585
-- formula-valuation structural premise follows, no separate ArenaOK hypothesis.
def ParsedArenaRows (G:ArenaTables A)(w b K ua uc:A.α):Prop :=
  ∀i,ltP A i K→ArenaRow A P w b i (beta E ua uc i) (beta E ua uc (A.succ i))
       (opAt A P G i) (leftAt A P G i) (rightAt A P G i) (varAt A P G i)

theorem parsed_arena_ok (G:ArenaTables A)(w b K ua uc:A.α)
    (h:ParsedArenaRows A P G w b K ua uc):ArenaOK A P G K:=by
  intro i hi
  exact arenaRow_normalized_bounds A P _ _ _ _ _ _ _ _ _ (h i hi)

theorem parsed_arena_cursor_paid (G:ArenaTables A)(w b K ua uc:A.α)
    (h:ParsedArenaRows A P G w b K ua uc):
    ∀i,ltP A i K→ltP A (beta E ua uc i) (beta E ua uc (A.succ i))∧
      leP A (beta E ua uc (A.succ i)) b:=by
  intro i hi
  exact arenaRow_paid A P _ _ _ _ _ _ _ _ _ (h i hi)

#print axioms arenaRow_normalized_bounds
#print axioms arenaRow_paid
#print axioms parsed_arena_ok
#print axioms parsed_arena_cursor_paid
end ATG.PAResearch.R2601
