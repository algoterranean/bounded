import PaperIIINativeLargePacked

namespace ATGPaperIIINativeLargeHostProjection
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanRank
open ATGPaperIIINativeSelector ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
open ATGPaperIIINativePackedProject
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {M : Model} (BF : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include BF HV s

theorem headBase_mono (q ns nl : M.Num) (h:M.le ns nl) :
    M.le (headBaseM M q ns) (headBaseM M q nl) := by
  unfold headBaseM
  exact add_le_add_left BF HV s _ _ _ (add_le_add_right BF HV s _ _ _ h)

theorem well_larger (q ns nl T : M.Num) (h:M.le ns nl) (f : Field M)
    (hf : Well M q ns T f) : Well M q nl T f := by
  cases f <;> try exact hf
  case input h' => exact le_trans BF HV s _ _ _ hf (suc_le_suc BF _ _ h)

theorem before_headBase_state (q n c : M.Num) (hc:M.le c (suc M q)) :
    strict M c (headBaseM M q n) := by
  unfold headBaseM
  have hh:strict M c (M.add q (nv M 2)) := by
    rw [width_suc BF HV s]
    exact (BF.B11 _ _).mp hc
  exact strict_le_trans BF HV s _ _ _ hh (BF.B8 _ _)

theorem before_headBase_input (q n h : M.Num) (hh:M.le h (suc M n)) :
    strict M (inCol M q h) (headBaseM M q n) := by
  unfold inCol headBaseM
  have hh':strict M h (M.add n (nv M 2)) := by
    rw [width_suc BF HV s]
    exact (BF.B11 _ _).mp hh
  exact add_strict_left BF HV s _ _ _ hh'

theorem rowTransfer_front (q b ns nl T : M.Num) (Ws : M.Str) (i c : M.Num)
    (h:M.le ns nl) (hc:strict M c (headBaseM M q ns)) :
    rowTransfer M q b ns nl T Ws i c ↔ RowRead M q b ns T Ws i c := by
  constructor
  · rintro (⟨_,hbit⟩|⟨u,_,he,_⟩)
    · exact hbit
    · have hle : M.le (headBaseM M q ns) c :=
        le_trans BF HV s _ _ _ (headBase_mono BF HV s q ns nl h) (he.symm ▸ BF.B8 _ _)
      exact False.elim (hc.2 (BF.B7 _ _ hc.1 hle))
  · exact fun hbit=>Or.inl ⟨hc,hbit⟩

theorem rowTransfer_tail (q b ns nl T : M.Num) (Ws : M.Str) (i u : M.Num)
    (h:M.le ns nl) (hu:M.le u (rowSizeM M q nl T)) :
    rowTransfer M q b ns nl T Ws i (M.add (headBaseM M q nl) u) ↔
      RowRead M q b ns T Ws i (M.add (headBaseM M q ns) u) := by
  constructor
  · rintro (⟨hf,_⟩|⟨v,_,he,hbit⟩)
    · have hle : M.le (headBaseM M q ns) (M.add (headBaseM M q nl) u) := le_trans BF HV s _ _ _ (headBase_mono BF HV s q ns nl h) (BF.B8 _ _)
      exact False.elim (hf.2 (BF.B7 _ _ hf.1 hle))
    · have he' := add_cancel_left BF HV s _ _ _ he
      rw [←he'] at hbit;exact hbit
  · exact fun hb=>Or.inr ⟨u,hu,rfl,hb⟩

def tailOffset (M : Model) (T : M.Num) : Field M→M.Num
  | .head j h=>M.add (M.mul j (suc M T)) h
  | .cell j h b=>M.add (M.mul (nv M 2) (suc M T)) (M.add (M.mul (nv M 2) (M.add (M.mul j (suc M T)) h)) b)
  | .outLen l=>M.add (M.mul (nv M 2) (suc M T)) (M.add (M.mul (nv M 4) (suc M T)) l)
  | .outBit l=>M.add (M.mul (nv M 2) (suc M T)) (M.add (M.mul (nv M 4) (suc M T)) (M.add (suc M T) l))
  | _=>M.zero

theorem tail_field_addr (q n T : M.Num) (f : Field M) (hf : tag f≥2) :
    addr M q n T f=M.add (headBaseM M q n) (tailOffset M T f) := by
  cases f <;> simp_all [tag,addr,headCol,cellCol,cellBaseM,outLenCol,outBitCol,outBaseM,tailOffset,add_assoc BF HV s]

theorem common_field_projection (q b ns nl T : M.Num) (Ws Wl : M.Str) (i : M.Num)
    (h:M.le ns nl)
    (H : ∀ c,strict M c (rowSizeM M q nl T)→
      (RowRead M q b nl T Wl i c ↔ rowTransfer M q b ns nl T Ws i c))
    (f : Field M) (hf:Well M q ns T f) :
    RowRead M q b nl T Wl i (addr M q nl T f) ↔ RowRead M q b ns T Ws i (addr M q ns T f) := by
  have hfL:=well_larger BF HV s q ns nl T h f hf
  have hi:=field_inside BF HV s q nl T f hfL
  rw [H _ hi]
  cases f with
  | state c => exact rowTransfer_front BF HV s _ _ _ _ _ _ _ _ h (before_headBase_state BF HV s _ _ _ hf)
  | input h' => exact rowTransfer_front BF HV s _ _ _ _ _ _ _ _ h (before_headBase_input BF HV s _ _ _ hf)
  | head j h' =>
    have he:=tail_field_addr BF HV s q nl T (.head j h') (by simp [tag])
    rw [he,tail_field_addr BF HV s q ns T (.head j h') (by simp [tag])]
    have hu:M.le (tailOffset M T (.head j h')) (rowSizeM M q nl T) := by
      apply le_trans BF HV s _ _ _ _ hi.1
      rw [he,add_comm BF HV s];exact BF.B8 _ _
    exact rowTransfer_tail BF HV s _ _ _ _ _ _ _ _ h hu
  | cell j h' b' =>
    have he:=tail_field_addr BF HV s q nl T (.cell j h' b') (by simp [tag])
    rw [he,tail_field_addr BF HV s q ns T (.cell j h' b') (by simp [tag])]
    have hu:M.le (tailOffset M T (.cell j h' b')) (rowSizeM M q nl T) := by
      apply le_trans BF HV s _ _ _ _ hi.1
      rw [he,add_comm BF HV s];exact BF.B8 _ _
    exact rowTransfer_tail BF HV s _ _ _ _ _ _ _ _ h hu
  | outLen l =>
    have he:=tail_field_addr BF HV s q nl T (.outLen l) (by simp [tag])
    rw [he,tail_field_addr BF HV s q ns T (.outLen l) (by simp [tag])]
    have hu:M.le (tailOffset M T (.outLen l)) (rowSizeM M q nl T) := by
      apply le_trans BF HV s _ _ _ _ hi.1
      rw [he,add_comm BF HV s];exact BF.B8 _ _
    exact rowTransfer_tail BF HV s _ _ _ _ _ _ _ _ h hu
  | outBit l =>
    have he:=tail_field_addr BF HV s q nl T (.outBit l) (by simp [tag])
    rw [he,tail_field_addr BF HV s q ns T (.outBit l) (by simp [tag])]
    have hu:M.le (tailOffset M T (.outBit l)) (rowSizeM M q nl T) := by
      apply le_trans BF HV s _ _ _ _ hi.1
      rw [he,add_comm BF HV s];exact BF.B8 _ _
    exact rowTransfer_tail BF HV s _ _ _ _ _ _ _ _ h hu

theorem extra_input_projection (q b ns nl T : M.Num) (Ws Wl : M.Str) (i h : M.Num)
    (hh:M.le h (suc M nl)) (hExtra:strict M (suc M ns) h)
    (H : ∀ c,strict M c (rowSizeM M q nl T)→
      (RowRead M q b nl T Wl i c ↔ rowTransfer M q b ns nl T Ws i c)) :
    ¬RowRead M q b nl T Wl i (inCol M q h) := by
  intro hbit
  have hc:=field_inside BF HV s q nl T (.input h) hh
  have hBelow := before_headBase_input BF HV s q nl h hh
  have hAbove : M.le (headBaseM M q ns) (inCol M q h) := by
    unfold headBaseM inCol
    rw [width_suc BF HV s ns]
    exact add_le_add_left BF HV s _ _ _ (suc_le_of_strict BF _ _ hExtra)
  rcases (H _ hc).mp hbit with ⟨hF,_⟩|⟨u,hu,he,_⟩
  · exact hF.2 (BF.B7 _ _ hF.1 hAbove)
  · change inCol M q h=M.add (headBaseM M q nl) u at he
    exact hBelow.2 (BF.B7 _ _ hBelow.1 (he.symm ▸ BF.B8 _ _))

structure LargeProjection (M : Model) (q : Nat) (ns nl T : M.Num) (Ws Wl : M.Str) : Prop where
  length : M.length Wl=suc M (totalM M q nl T)
  marker : M.bit (totalM M q nl T) Wl
  rank : RankBits M Wl q
  common : ∀ i,M.le i T→∀ f,Well M (nv M q) ns T f→
    (RowRead M (nv M q) (nv M (width q)) nl T Wl i (addr M (nv M q) nl T f) ↔
      RowRead M (nv M q) (nv M (width q)) ns T Ws i (addr M (nv M q) ns T f))
  extra : ∀ i,M.le i T→∀ h,M.le h (suc M nl)→strict M (suc M ns) h→
    ¬RowRead M (nv M q) (nv M (width q)) nl T Wl i (inCol M (nv M q) h)

theorem large_projection_create (M : Model) (HV : Satisfies M V0.Axiom) (q : Nat) (ns nl T : M.Num) (Ws : M.Str)
    (h:M.le ns nl) : ∃ Wl,LargeProjection M q ns nl T Ws Wl := by
  let s : SEnv M:=fun _=>Ws
  let BF:=basic_facts M HV s
  obtain ⟨Wl,hL,hMark,hR,hRow⟩:=large_packed_project M HV q ns nl T Ws
  refine ⟨Wl,hL,hMark,hR,?_,?_⟩
  · intro i hi f hf
    exact common_field_projection BF HV s _ _ _ _ _ _ _ _ h (hRow i hi) f hf
  · intro i hi u hu he
    exact extra_input_projection BF HV s _ _ _ _ _ _ _ _ u hu he (hRow i hi)

#print axioms common_field_projection
#print axioms extra_input_projection
#print axioms large_projection_create
end ATGPaperIIINativeLargeHostProjection
