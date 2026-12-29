import RuntimeCoverage
import PaperIIPCMSizeSynthesis
namespace ATG.PaperII.BatchRuntime2443
open BatchModel (Raw Row Pack ValidPack residual residualBudget residual_polynomial negativeRaws val)
open PCMEnum (Routine routineAt)
open PCMClocked (searchValue decisionValue searchCert decisionCert)
open PCMSizeSynthesis (searchValue_length clockBudget)

theorem rowDecode_sound (w:Raw)(r:Row)(h:rowDecode w=some r):rowEncode r=w:=by
  unfold rowDecode at h
  cases he:ConePack.decode w with
  | none=>simp [he,Bind.bind,Option.bind] at h
  | some L=>
    have hc:=ConePack.decode_sound w L he
    simp [he,Bind.bind,Option.bind] at h
    split at h
    · rename_i F b a heq
      obtain rfl:=Option.some.inj h
      exact hc
    · contradiction

theorem parseRows_sound (ws:List Raw)(rows:List Row)(h:parseRows ws=some rows):
    rows.map rowEncode=ws:=by
  induction ws generalizing rows with
  | nil=>simp [parseRows] at h; simp [←h]
  | cons w ws ih=>
    unfold parseRows at h
    cases he:rowDecode w with
    | none=>simp [he,Bind.bind,Option.bind] at h
    | some r=>
      cases hh:parseRows ws with
      | none=>simp [he,hh,Bind.bind,Option.bind] at h
      | some rs=>
        simp [he,hh,Bind.bind,Option.bind] at h
        rw [←h,List.map_cons,rowDecode_sound _ _ he,ih rs hh]

theorem packDecode_sound (w:Raw)(p:Pack)(h:packDecode w=some p):
    packEncode p=w:=by
  unfold packDecode at h
  cases he:ConePack.decode w with
  | none=>simp [he,Bind.bind,Option.bind] at h
  | some L=>
    have hc:=ConePack.decode_sound w L he
    simp [he,Bind.bind,Option.bind] at h
    cases L with
    | nil=>simp at h
    | cons body L=>
      cases L with
      | nil=>simp at h
      | cons receipt tail=>
        cases tail with
        | cons a tail=>simp at h
        | nil=>
          cases hb:ConePack.decode body with
          | none=>simp [hb] at h
          | some ws=>
            cases hr:parseRows ws with
            | none=>simp [hb,hr] at h
            | some rows=>
              simp [hb,hr] at h
              rw [←h,packEncode,parseRows_sound _ _ hr,ConePack.decode_sound _ _ hb]
              exact hc

theorem source_clock (i m:Nat):
    (searchValue (routineAt i) (sourceSeed m)).length ≤ (m+2)^(routineAt i).degree := by
  simpa [clockBudget,sourceSeed,PaperI.Native.mark] using searchValue_length (routineAt i) (sourceSeed m)

theorem generator_size (i m:Nat):
    ((generator i m).map List.length).sum+(generator i m).length ≤ (m+2)^(routineAt i).degree:=by
  unfold generator
  cases h:ConePack.decode (searchValue (routineAt i) (sourceSeed m)) with
  | none=>simp
  | some ws=>
    have hs:=source_clock i m
    rw [←ConePack.decode_sound _ _ h,ConePack.encode_exact] at hs
    simp
    omega

theorem pack_size (j m:Nat)(p:Pack)(h:produced j m=some p):
    (packEncode p).length ≤ (m+2)^(routineAt j).degree:=by
  rw [packDecode_sound _ _ h]
  exact source_clock j m

theorem row_size (r:Row):r.raw.length+7≤(rowEncode r).length:=by
  unfold rowEncode
  rw [ConePack.encode_exact]
  simp
  omega

theorem neg_budget_bound (p:Pack):
    residualBudget (negativeRaws p)≤(p.rows.map (fun r=>(rowEncode r).length)).sum:=by
  unfold residualBudget negativeRaws
  induction p.rows with
  | nil=>simp
  | cons r rs ih=>
    by_cases h:r.bit=true
    · simp [h] at *
      have hh:=row_size r
      omega
    · have h0:r.bit=false:=by cases hr:r.bit <;> simp_all
      simp [h0] at *
      have hh:=row_size r
      omega

theorem pack_fields_size (p:Pack):
    (p.rows.map (fun r=>(rowEncode r).length)).sum+p.receipt.length≤(packEncode p).length:=by
  unfold packEncode
  rw [ConePack.encode_exact]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
  rw [ConePack.encode_exact]
  simp [List.map_map,Function.comp_def]
  omega

theorem budget_paid (j m:Nat)(p:Pack)(h:produced j m=some p):
    residualBudget (negativeRaws p)+p.receipt.length≤(m+2)^(routineAt j).degree:=by
  exact (Nat.add_le_add_right (neg_budget_bound p) _).trans ((pack_fields_size p).trans (pack_size j m p h))

def residualCap (B:Nat):Nat:=B+7+B*((B+3)*(3*(B+1)+6)+6)

theorem cap_mono {A B:Nat}(h:A≤B):residualCap A≤residualCap B:=by
  unfold residualCap
  have hp:(A+3)*(3*(A+1)+6)≤(B+3)*(3*(B+1)+6):=Nat.mul_le_mul (by omega) (by omega)
  exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul h (by omega))

theorem residual_paid (j m:Nat)(p:Pack)(h:produced j m=some p):
    let B:=(m+2)^(routineAt j).degree
    (residual (negativeRaws p)).length≤residualCap B:=by
  exact (residual_polynomial _).trans (cap_mono (by have:=budget_paid j m p h;omega))

/-- Every successful residual checker is on an explicitly paid
polynomial-size actual framed input, no arbitrary supplied code. -/
theorem checker_input_paid (j m:Nat)(p:Pack)(h:produced j m=some p):
    let B:=(m+2)^(routineAt j).degree
    (ConePack.encode [sourceSeed m,residual (negativeRaws p),p.receipt]).length≤
      2*(m+1+residualCap B+B)+7:=by
  have hr:=residual_paid j m p h
  have hp:=budget_paid j m p h
  rw [ConePack.encode_exact]
  simp [sourceSeed,PaperI.Native.mark]
  omega

/-- Actual clocked search and negative receipt computations have genuine
checked native certificates (including exact rejection/timeout semantics).
This is stage-level physical records, not a single interpreter trace. -/
theorem stage_records (r:Routine)(m:Nat)(F:Raw)(ij:Nat×Nat)(row:Row)
    (h:stage r m F ij=some row):
    ∃ p cG cH,
      produced ij.2 m=some p ∧
      searchCert (routineAt ij.1) (sourceSeed m) cG =
        some (searchValue (routineAt ij.1) (sourceSeed m)) ∧
      searchCert (routineAt ij.2) (sourceSeed m) cH =
        some (packEncode p) ∧
      (negativeRaws p≠[] → ∃ cR,
        decisionCert r (ConePack.encode [sourceSeed m,residual (negativeRaws p),p.receipt]) cR=some true) := by
  obtain ⟨p,hp,hvalid,hr,hF⟩:=stage_sound r m F ij row h
  obtain ⟨cG,hG⟩:=PCMClocked.searchCert_complete (routineAt ij.1) (sourceSeed m)
  obtain ⟨cH,hH⟩:=PCMClocked.searchCert_complete (routineAt ij.2) (sourceSeed m)
  have he:=packDecode_sound _ _ hp
  refine ⟨p,cG,cH,hp,hG,by rw [he];exact hH,?_⟩
  intro hn
  obtain ⟨cR,hR⟩:=PCMClocked.decisionCert_complete r
    (ConePack.encode [sourceSeed m,residual (negativeRaws p),p.receipt])
  have hc:=hvalid.2.2.2 hn
  exact ⟨cR,by rw [hR]; exact congrArg some hc⟩

#print axioms rowDecode_sound
#print axioms parseRows_sound
#print axioms packDecode_sound
#print axioms source_clock
#print axioms generator_size
#print axioms pack_size
#print axioms budget_paid
#print axioms residual_paid
#print axioms checker_input_paid
#print axioms stage_records
end ATG.PaperII.BatchRuntime2443
