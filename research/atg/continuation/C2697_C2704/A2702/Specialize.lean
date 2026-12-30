import BatchCoverage
import RawGuard
namespace ATG.PaperII.CensusSpecialize2702
open BatchModel PCMClocked PCMEnum RawGuard2694 ConePack

def rowEncode (r:Row):Raw := encode [r.raw,[r.bit],r.witness]
def rowDecode (w:Raw):Option Row := do
  let [F,[b],v] ← decode w | none
  pure ⟨F,b,v⟩
def decodeRows : List Raw→Option (List Row)
  | []=>some []
  | w::ws=>do let r←rowDecode w;let rs←decodeRows ws;pure (r::rs)

def packEncode (p:Pack):Raw := encode [encode (p.rows.map rowEncode),p.receipt]
def packDecode (w:Raw):Option Pack := do
  let [body,c] ← decode w | none
  let ws ← decode body
  let rs ← decodeRows ws
  pure ⟨rs,c⟩

theorem rowDecode_encode (r:Row): rowDecode (rowEncode r)=some r := by
  cases r
  simp [rowDecode,rowEncode,decode_complete,Bind.bind,Option.bind]

theorem rowsDecode_encode (rs:List Row):
    decodeRows (rs.map rowEncode) = some rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>simp [decodeRows,rowDecode_encode,ih,Bind.bind,Option.bind]

theorem packDecode_encode (p:Pack): packDecode (packEncode p)=some p := by
  cases p
  simp [packDecode,packEncode,decode_complete,rowsDecode_encode,Bind.bind,Option.bind]

def validB (R:Checker)(N:Nat)(C:List Raw)(p:Pack):Bool :=
  (p.rows.map Row.raw == C) &&
  p.rows.all (fun r => (RawParser.parse r.raw).isSome && (!r.bit || val r.raw r.witness)) &&
  ((negativeRaws p).isEmpty || R N (residual (negativeRaws p)) p.receipt)

theorem validB_sound (R:Checker)(N:Nat)(C:List Raw)(p:Pack)
    (h:validB R N C p=true):ValidPack R N C p := by
  simp only [validB,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  refine ⟨h.1.1,?_,?_,?_⟩
  · intro r hr; exact (by simpa only [Bool.and_eq_true] using h.1.2 r hr : (RawParser.parse r.raw).isSome=true ∧ (!r.bit || val r.raw r.witness)=true).1
  · intro r hr hb
    have hv : (!r.bit || val r.raw r.witness)=true := (by simpa only [Bool.and_eq_true] using h.1.2 r hr : (RawParser.parse r.raw).isSome=true ∧ (!r.bit || val r.raw r.witness)=true).2
    simpa [hb] using hv
  · intro hn
    cases he:negativeRaws p with
    | nil=>contradiction
    | cons a as=>simpa [he] using h.2

def firstRow (F:Raw):List Row → Option Row
  | []=>none
  | r::rs=>if r.raw=F then some r else firstRow F rs

theorem firstRow_sound (F:Raw)(rs:List Row)(r:Row)
    (h:firstRow F rs=some r):r∈rs ∧ r.raw=F := by
  induction rs with
  | nil=>simp [firstRow] at h
  | cons a rs ih=>
    by_cases he:a.raw=F
    · have hh:a=r := by simpa [firstRow,he] using h
      subst a; exact ⟨by simp,he⟩
    · have hh := ih (by simpa [firstRow,he] using h)
      exact ⟨List.mem_cons_of_mem _ hh.1,hh.2⟩

def projectRows (p:Pack):List Raw→Option (List Row)
  | []=>some []
  | F::L=>do let r←firstRow F p.rows;let rs←projectRows p L;pure (r::rs)

theorem projectRows_sound (p:Pack)(L:List Raw)(rs:List Row)
    (h:projectRows p L=some rs):
    rs.map Row.raw=L ∧ ∀ r∈rs, r∈p.rows := by
  induction L generalizing rs with
  | nil=>have hr:[] = rs := by simpa [projectRows] using h
         subst rs; simp
  | cons F L ih=>
    cases he:firstRow F p.rows with
    | none=>simp [projectRows,he,Bind.bind,Option.bind] at h
    | some r=>
      cases hm:projectRows p L with
      | none=>simp [projectRows,he,hm,Bind.bind,Option.bind] at h
      | some tail=>
        have hr:r::tail=rs:=by
          simpa [projectRows,he,hm,Bind.bind,Option.bind] using h
        subst rs
        obtain ⟨hmem,hraw⟩:=firstRow_sound _ _ _ he
        obtain ⟨hmap,hsub⟩:=ih tail hm
        refine ⟨by simp [hraw,hmap],?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with h|h
        · rwa [h]
        · exact hsub a h

def subPack (R:Checker)(N:Nat)(C L:List Raw)(wire:Raw):Option (Pack × Pack) := do
  let p ← packDecode wire
  if validB R N C p then
    let rs ← projectRows p L
    pure (p,⟨rs,[]⟩)
  else none

def fixedLift (p s:Pack)(w:Raw):Raw :=
  match projectResidual (negativeRaws s) w with
  | none=>[]
  | some (j,a)=>match (negativeRaws s)[j]? with
     | none=>[]
     | some F=>liftPack p F a

theorem subPack_transport (R:Checker)(N:Nat)(C L:List Raw)(wire:Raw)
    (p s:Pack)(h:subPack R N C L wire=some (p,s)):
    ValidPack R N C p ∧ s.rows.map Row.raw=L ∧
    (∀ r∈s.rows, (RawParser.parse r.raw).isSome=true) ∧
    (∀ r∈s.rows, r.bit=true → val r.raw r.witness=true) ∧
    ∀ w, val (residual (negativeRaws s)) w=true →
      R N (residual (negativeRaws p)) p.receipt=true ∧
      val (residual (negativeRaws p)) (fixedLift p s w)=true := by
  unfold subPack at h
  cases hd:packDecode wire with
  | none=>simp [hd,Bind.bind,Option.bind] at h
  | some p0=>
    cases hb:validB R N C p0 with
    | false=>simp [hd,hb,Bind.bind,Option.bind] at h
    | true=>
      cases hr:projectRows p0 L with
      | none=>simp [hd,hb,hr,Bind.bind,Option.bind] at h
      | some rs=>
        have hpair:(p0, ({rows:=rs,receipt:=[]}:Pack))=(p,s):=by
          simpa [hd,hb,hr,Bind.bind,Option.bind] using h
        have hp0:p0=p := congrArg Prod.fst hpair
        have hs0:({rows:=rs,receipt:=[]}:Pack)=s := congrArg Prod.snd hpair
        subst p; subst s
        have hp:=validB_sound _ _ _ _ hb
        obtain ⟨hmap,hsub⟩:=projectRows_sound _ _ _ hr
        refine ⟨hp,hmap,fun r hm=>hp.2.1 r (hsub r hm),
          fun r hm hb=>hp.2.2.1 r (hsub r hm) hb,?_⟩
        intro w hw
        obtain ⟨j,F,a,hproj,hf,ha⟩:=project_residual _ _ hw
        have hm:F∈negativeRaws {rows:=rs,receipt:=[]} := List.mem_of_getElem? hf
        obtain ⟨r,hr,he⟩:=List.mem_map.mp hm
        have hfr:=List.mem_filter.mp hr
        have hneg:r.bit=false := by simpa using hfr.2
        have hmem:=neg_mem p0 r (hsub r hfr.1) hneg
        have hnon:negativeRaws p0≠[] := by intro hn;rw [hn] at hmem;contradiction
        refine ⟨hp.2.2.2 hnon,?_⟩
        unfold fixedLift
        simp only [hproj,hf]
        unfold liftPack
        rw [←he] at ha ⊢
        exact lift_residual _ _ _ _ (rawIndex_correct _ _ hmem) ha

#print axioms rowDecode_encode
#print axioms rowsDecode_encode
#print axioms packDecode_encode
#print axioms validB_sound
#print axioms firstRow_sound
#print axioms projectRows_sound
#print axioms subPack_transport
end ATG.PaperII.CensusSpecialize2702
