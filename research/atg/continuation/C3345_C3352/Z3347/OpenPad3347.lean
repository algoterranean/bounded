import PaperII
namespace ATG.PaperII.OpenPad3347
open Selector
def taut : List Literal := [⟨0,true⟩,⟨0,false⟩]
def pad (f:CNF)(k:Nat):CNF:=f++List.replicate k taut
def padRaw (F:Word)(k:Nat):Word:=
  match RawParser.parse F with
  | some f=>encodeCNF (pad f k)
  | none=>encodeCNF [[]]
def liftBody (f:CNF)(k:Nat)(a:Word):Word:=
  if formulaWidth f=0 ∧ 0<k then [false] else a
def projectBody (f:CNF)(a:Word):Word:=a.take (formulaWidth f)

theorem padWidth (f:CNF)(k:Nat):formulaWidth (pad f k)=max (formulaWidth f) (if k=0 then 0 else 1):=by
  apply Nat.le_antisymm
  · apply width_le
    intro c hc l hl
    rcases List.mem_append.mp hc with h|h
    · have hh:=literal_lt_width h hl;omega
    · have hc':c=taut:=by simpa using (List.mem_replicate.mp h).2
      have hk:k≠0:=by intro he;subst k;simp at h
      subst c
      simp [taut] at hl
      rcases hl with rfl|rfl <;> simpa [hk] using Nat.le_max_right (formulaWidth f) 1
  · apply Nat.max_le.mpr
    constructor
    · apply width_le
      intro c hc l hl
      have hh:=literal_lt_width (f:=pad f k) (List.mem_append_left _ hc) hl
      omega
    · by_cases hk:k=0
      · simp [hk]
      · have hc:taut∈pad f k:=List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
        have hl:⟨0,true⟩∈taut:=by simp [taut]
        have hh:=literal_lt_width hc hl
        simpa [hk] using (Nat.succ_le_of_lt hh)

theorem tautBody(a:Word)(ha:0<a.length):∃l∈taut,litTrue a l=true:=by
  cases a with
  | nil=>simp at ha
  | cons b a=>cases b
              · exact ⟨⟨0,false⟩,by simp [taut],by simp [litTrue]⟩
              · exact ⟨⟨0,true⟩,by simp [taut],by simp [litTrue]⟩

theorem liftVerifies (f:CNF)(k:Nat)(a:Word)(ha:semanticVerify f a=true):
    semanticVerify (pad f k) (liftBody f k a)=true:=by
  obtain ⟨hl,hb⟩:=(semantic_iff _ _).mp ha
  have hw:=padWidth f k
  apply (semantic_iff _ _).mpr
  constructor
  · unfold liftBody;split
    · rename_i h
      simp [hw,h.1,show k≠0 from by omega]
    · rename_i h
      by_cases hk:k=0
      · simp [hk,pad,hl]
      · have hp:formulaWidth f>0:=by omega
        simp [hw,hk,hl,Nat.max_eq_left (by omega : 1≤formulaWidth f)]
  · intro c hc
    rcases List.mem_append.mp hc with h|h
    · unfold liftBody
      split
      · rename_i hh
        obtain ⟨l,hl',_⟩:=hb c h
        have hp:=literal_lt_width h hl'
        omega
      · exact hb c h
    · have hc':c=taut:=(List.mem_replicate.mp h).2
      subst c
      apply tautBody
      unfold liftBody;split
      · simp
      · rename_i hh
        have hk:k≠0:=by intro e;subst k;simp at h
        omega

theorem projectVerifies(f:CNF)(k:Nat)(a:Word)(ha:semanticVerify (pad f k) a=true):
    semanticVerify f (projectBody f a)=true:=by
  obtain ⟨hl,hb⟩:=(semantic_iff _ _).mp ha
  have hw:=padWidth f k
  apply restrict_verifies f a (by omega)
  intro c hc
  exact hb c (List.mem_append_left _ hc)

def liftRaw(F w:Word)(k:Nat):Word:=
  match RawParser.parse F,RawParser.stripMarker w with
  | some f,some a=>liftBody f k a++[true]
  | _,_=>[true]
def projectRaw(F w:Word):Word:=
  match RawParser.parse F,RawParser.stripMarker w with
  | some f,some a=>projectBody f a++[true]
  | _,_=>[true]

theorem padLiftRaw(F w:Word)(k:Nat)(hw:RawParser.verify F w=true):
    RawParser.verify (padRaw F k) (liftRaw F w k)=true:=by
  obtain ⟨a,ha,f,hf,hsem⟩:=(RawParser.verify_iff _ _).mp hw
  rw [←ha,←hf]
  simp only [padRaw,liftRaw,RawParser.parse_complete,(RawParser.stripMarker_iff _ _).mpr rfl,RawParser.verify]
  exact liftVerifies f k a hsem

theorem padProjectRaw(F w:Word)(k:Nat)(hw:RawParser.verify (padRaw F k) w=true):
    RawParser.verify F (projectRaw F w)=true:=by
  obtain ⟨a,ha,g,hg,hsem⟩:=(RawParser.verify_iff _ _).mp hw
  cases hf:RawParser.parse F with
  | none=>
    have he:g=[[]]:=RawParser.formula_encoding_injective (hg.trans (by simp [padRaw,hf]))
    rw [he,emptyClause_semantic_reject] at hsem;contradiction
  | some f=>
    have he:g=pad f k:=RawParser.formula_encoding_injective (hg.trans (by simp [padRaw,hf]))
    subst g
    rw [←ha]
    simp only [projectRaw,hf,(RawParser.stripMarker_iff _ _).mpr rfl,RawParser.verify]
    exact projectVerifies f k a hsem

theorem tautEncodedLength : (encodeClause taut).length=24 := by decide

theorem repeatTautLength (k:Nat):(((List.replicate k taut).map encodeClause).flatten).length=24*k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [List.replicate_succ,List.map_cons,List.flatten_cons,List.length_append,tautEncodedLength,ih,Nat.mul_succ]
    omega

theorem padRawLength(F:Word)(k:Nat)(hf:(RawParser.parse F).isSome=true):
    (padRaw F k).length=F.length+24*k:=by
  cases h:RawParser.parse F with
  | none=>simp [h] at hf
  | some f=>
    have he:=RawParser.parse_sound h
    unfold padRaw
    rw [h]
    simp [pad,encodeCNF,List.map_append,List.flatten_append,tautEncodedLength]
    have hh: (encodeCNF f).length=F.length:=congrArg List.length he
    simp [encodeCNF] at hh
    omega

#print axioms padWidth
#print axioms tautBody
#print axioms liftVerifies
#print axioms projectVerifies
#print axioms padLiftRaw
#print axioms padProjectRaw
#print axioms padRawLength
end ATG.PaperII.OpenPad3347
