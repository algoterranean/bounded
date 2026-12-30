import PaidBound
namespace ATG.PaperII.CensusESCov2710
open BatchModel CensusSpecialize2702 ConePack
open PCMClocked PCMEnum PCMNativeCert RawGuard2694
open PaperI.Native (mark)

abbrev Mask := List BatchModel.Row

/-- No receipt field exists in this raw format. -/
def maskEncode (rs:Mask):Raw := encode (rs.map rowEncode)
def maskDecode (wire:Raw):Option Mask := do
  let ws←decode wire
  decodeRows ws

theorem mask_roundtrip (rs:Mask):maskDecode (maskEncode rs)=some rs := by
  simp [maskDecode,maskEncode,decode_complete,rowsDecode_encode,Bind.bind,Option.bind]

def positiveValid (C:List Raw)(rs:Mask):Bool :=
  (rs.map BatchModel.Row.raw==C) &&
  rs.all (fun r=>(RawParser.parse r.raw).isSome && (!r.bit || val r.raw r.witness))

theorem positiveValid_exact (C:List Raw)(rs:Mask):
    positiveValid C rs=true ↔
    rs.map BatchModel.Row.raw=C ∧
    (∀ r∈rs,(RawParser.parse r.raw).isSome=true) ∧
    (∀ r∈rs,r.bit=true→val r.raw r.witness=true) := by
  constructor
  · intro h
    simp only [positiveValid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    refine ⟨h.1,?_,?_⟩
    · intro r hm;have hh:=h.2 r hm; simp only [Bool.and_eq_true] at hh;exact hh.1
    · intro r hm hb;have hh:=h.2 r hm;simp [hb,Bool.and_eq_true] at hh;exact hh.2
  · rintro ⟨hm,hl,hw⟩
    simp only [positiveValid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
    refine ⟨hm,?_⟩
    intro r hr
    cases hb:r.bit
    · simp [hl r hr,hb]
    · simp [hl r hr,hb,hw r hr hb]

def activeMask (C:List Raw)(wire:Raw):Option Mask := do
  let rs←maskDecode wire
  if positiveValid C rs then some rs else none

theorem activeMask_exact (C:List Raw)(rs:Mask):
    activeMask C (maskEncode rs)=some rs ↔ positiveValid C rs=true := by
  simp only [activeMask,mask_roundtrip,Bind.bind,Option.bind]
  split <;> simp_all

def asPack (rs:Mask):Pack := ⟨rs,[]⟩
def negatives (rs:Mask):List Raw := negativeRaws (asPack rs)

/-- Certificate-free exact residual predicate for a fixed supplier output. -/
def activeResidual (C:List Raw)(wire F:Raw):Bool :=
  match activeMask C wire with
  | none=>false
  | some rs=> !(negatives rs).isEmpty && residual (negatives rs)==F

def missed (rs:Mask)(i:Nat)(a:Raw):Bool :=
  match rs[i]? with
  | none=>false
  | some r=> !r.bit && val r.raw a

/-- Literal original occurrence of a negative raw row, separately from
the ordinal inside the negative-only residual. Duplicates retained. -/
def locateNeg (F:Raw):Mask→Option Nat
  | []=>none
  | r::rs=>if !r.bit && r.raw==F then some 0 else (locateNeg F rs).map Nat.succ

theorem locateNeg_sound (F:Raw)(rs:Mask)(i:Nat)(h:locateNeg F rs=some i):
    ∃ r,rs[i]?=some r ∧ r.bit=false ∧ r.raw=F := by
  induction rs generalizing i with
  | nil=>simp [locateNeg] at h
  | cons r rs ih=>
    by_cases hb:(!r.bit && r.raw==F)=true
    · have hi:0=i:=by simpa [locateNeg,hb] using h
      subst i
      simp only [Bool.and_eq_true,beq_iff_eq] at hb
      exact ⟨r,rfl,by simpa using hb.1,hb.2⟩
    · cases he:locateNeg F rs with
      | none=>simp [locateNeg,hb,he] at h
      | some j=>
        have hi:j+1=i:=by simpa [locateNeg,hb,he,Nat.succ_eq_add_one] using h
        subst i
        obtain ⟨a,ha,hb,hf⟩:=ih j he
        exact ⟨a,by simpa using ha,hb,hf⟩

theorem locateNeg_complete (F:Raw)(rs:Mask)(h:F∈negatives rs):
    ∃ i, locateNeg F rs=some i := by
  induction rs with
  | nil=>simp [negatives,negativeRaws,asPack] at h
  | cons r rs ih=>
    by_cases hb:(!r.bit && r.raw==F)=true
    · exact ⟨0,by simp [locateNeg,hb]⟩
    · have hh:F∈negatives rs := by
        unfold negatives negativeRaws asPack at h ⊢
        simp only [List.filter_cons] at h
        split at h
        · simp only [List.map_cons,List.mem_cons] at h
          rcases h with he|hm
          · exfalso
            apply hb
            rename_i hbit
            simp [hbit,he]
          · exact hm
        · exact h
      obtain ⟨j,hj⟩:=ih hh
      exact ⟨j+1,by simp [locateNeg,hb,hj,Nat.succ_eq_add_one]⟩

/-- Explicit uniform witness-only extraction from the original residual
to an occurrence in the original census mask. -/
def fromResidual (rs:Mask)(w:Raw):Option (Nat×Raw) := do
  let (j,a)←projectResidual (negatives rs) w
  let F←(negatives rs)[j]?
  let i←locateNeg F rs
  pure (i,a)

theorem fromResidual_exact (rs:Mask)(w:Raw)
    (h:val (residual (negatives rs)) w=true):
    ∃ i a,fromResidual rs w=some (i,a) ∧ missed rs i a=true := by
  obtain ⟨j,F,a,hp,hF,ha⟩:=project_residual _ _ h
  obtain ⟨i,hi⟩:=locateNeg_complete F rs (List.mem_of_getElem? hF)
  obtain ⟨r,hr,hb,he⟩:=locateNeg_sound _ _ _ hi
  refine ⟨i,a,?_ ,?_⟩
  · simp [fromResidual,hp,hF,hi,Bind.bind,Option.bind]
  · simp [missed,hr,hb,he,ha]

def toResidual (rs:Mask)(i:Nat)(a:Raw):Raw :=
  match rs[i]? with
  | none=>[]
  | some r=>liftPack (asPack rs) r.raw a

theorem toResidual_exact (rs:Mask)(i:Nat)(a:Raw)(h:missed rs i a=true):
    val (residual (negatives rs)) (toResidual rs i a)=true := by
  cases hr:rs[i]? with
  | none=>simp [missed,hr] at h
  | some r=>
    have hh:=h
    simp only [missed,hr,Bool.and_eq_true] at hh
    have hm:r.raw∈negatives rs:=neg_mem (asPack rs) r (List.mem_of_getElem? hr) (by simpa using hh.1)
    simp only [toResidual,hr,liftPack]
    exact lift_residual _ _ _ _ (rawIndex_correct _ _ hm) hh.2

#print axioms mask_roundtrip
#print axioms positiveValid_exact
#print axioms activeMask_exact
#print axioms locateNeg_sound
#print axioms locateNeg_complete
#print axioms fromResidual_exact
#print axioms toResidual_exact
end ATG.PaperII.CensusESCov2710
