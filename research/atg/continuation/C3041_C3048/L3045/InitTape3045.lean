import FrameLive3037
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 3500000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7

-- During the real input scan, j false cells have been allocated.
-- The input extent n stays fixed; j is an independent PA quantity.
-- All other cells are blank including origin and unvisited tail.
def InitialTape3045(n T row j W:A.α):Prop:=
  ∀p,leP A p T→
    ¬(M).bit (cellAtI M q b n T row A.zero p) W∧
    ((M).bit (sc M (cellAtI M q b n T row A.zero p)) W↔ltP A A.zero p∧leP A p j)

include P in
theorem initReadBlank3045(n T row j W:A.α)(hp:leP A (A.succ j) T)
    (ht:InitialTape3045 A P n T row j W):
    pairAtI M W (cellAtI M q b n T row A.zero (A.succ j)) A.zero:=by
  obtain ⟨hl,hh⟩:=ht _ hp
  exact Or.inl ⟨rfl,hl,fun hb=>lt_not_le A C _ _ (lt_self_succ A C j) (hh.mp hb).2⟩

-- Exactly native write 1 (false trit) at the next blank, every other
-- cell unchanged in original workUpdateI, arbitrary model indices.
include P in
theorem initWrite3045(n T row j W:A.α)
    (h0:InitialTape3045 A P n T row j W)
    (h1:InitialTape3045 A P n T (sc M row) (A.succ j) W):
    workUpdateI M q b n T row A.zero (A.succ j) (oneA A) W:=by
  intro p hp
  obtain ⟨hl,hh⟩:=h0 p hp
  obtain ⟨hl',hh'⟩:=h1 p hp
  constructor
  · intro he
    subst p
    exact Or.inr (Or.inl ⟨rfl,hl',hh'.mpr ⟨succ_pos A C _,le_refl A C _⟩⟩)
  · intro hne
    have hiff:leP A p j↔leP A p (A.succ j):=by
      constructor
      · exact fun he=>le_trans A C _ _ _ he (lt_le A _ _ (lt_self_succ A C _))
      · intro he
        exact ((le_succ_cases A C _ _).mp he).resolve_right hne
    exact ⟨⟨fun hb=>False.elim (hl hb),fun hb=>False.elim (hl' hb)⟩,
      hh.trans ((and_congr Iff.rfl hiff).trans hh'.symm)⟩

#print axioms initReadBlank3045
#print axioms initWrite3045
end ATG.PAResearch.L2781
