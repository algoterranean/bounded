import PaperII

namespace Z2803
open ATG.PaperII
abbrev Checker:=Word→Word→Bool

-- Payload in the actual native literal signs. An initial empty clause
-- makes every tagged formula genuinely UNSAT, for EVERY payload.
def tagCNF (x:Word):CNF:=[]::x.map (fun b=>[⟨0,b⟩])
def tagRaw (x:Word):Word:=encodeCNF (tagCNF x)

def decodePayload : CNF → Option Word
  | []=>some []
  | [l]::cs=>if l.zeroBasedName=0 then (decodePayload cs).map (l.positive::·) else none
  | _=>none

def tagRead (F:Word):Option Word:=
  match RawParser.parse F with
  | some ([]::cs)=>decodePayload cs
  | _=>none

theorem payload_roundtrip (x:Word):decodePayload (x.map (fun b=>[⟨0,b⟩]))=some x:=by
  induction x with
  | nil=>rfl
  | cons b x ih=>simp [decodePayload,ih]

theorem payload_sound (cs:CNF)(x:Word)(h:decodePayload cs=some x):
    cs=x.map (fun b=>[⟨0,b⟩]) := by
  induction cs generalizing x with
  | nil=>simp [decodePayload] at h;subst x;rfl
  | cons c cs ih=>
    cases c with
    | nil=>simp [decodePayload] at h
    | cons l ls=>
      cases ls with
      | cons l' ls=>simp [decodePayload] at h
      | nil=>
        simp only [decodePayload] at h
        split at h
        · rename_i hzero
          cases hh:decodePayload cs with
          | none=>simp [hh] at h
          | some y=>
            simp [hh] at h
            subst x
            rw [ih y hh]
            congr
            cases l
            simp_all
        · contradiction

theorem tag_roundtrip (x:Word):tagRead (tagRaw x)=some x:=by
  simp [tagRead,tagRaw,tagCNF,RawParser.parse_complete,payload_roundtrip]

theorem tag_sound (F x:Word)(h:tagRead F=some x):F=tagRaw x:=by
  unfold tagRead at h
  split at h
  · rename_i cs hp
    rw [payload_sound cs x h] at hp
    exact (RawParser.parse_sound hp).symm
  · contradiction

theorem tag_unsat (x a:Word):RawParser.verify (tagRaw x) a=false:=by
  unfold RawParser.verify tagRaw
  rw [RawParser.parse_complete]
  cases h:RawParser.stripMarker a <;> simp [semanticVerify,tagCNF,h]

theorem tag_injective:Function.Injective tagRaw:=by
  intro x y h
  have he:=congrArg tagRead h
  rw [tag_roundtrip,tag_roundtrip] at he
  exact Option.some.inj he

-- Full standard proof-system wrapper. For tagged formulas the new
-- Q checker MUST validate R, never invoke a fallback that evades it.
-- Outside the tags both use the identical genuine old proof checker.
def P (old:Checker)(F z:Word):Bool:=
  match tagRead F with
  | some _=>z.isEmpty
  | none=>old F z
def Q (old R:Checker)(F z:Word):Bool:=
  match tagRead F with
  | some x=>R x z
  | none=>old F z

def Sound (old:Checker):Prop:=∀F z,old F z=true→∀a,RawParser.verify F a=false
def Complete (old:Checker):Prop:=∀F,(∃ f,RawParser.parse F=some f)→
  (∀a,RawParser.verify F a=false)→∃z,old F z=true

theorem P_sound (old:Checker)(h:Sound old):Sound (P old):=by
  intro F z hz a
  cases hh:tagRead F with
  | none=>exact h F z (by simpa [P,hh] using hz) a
  | some x=>rw [tag_sound F x hh];exact tag_unsat x a

theorem Q_sound (old R:Checker)(h:Sound old):Sound (Q old R):=by
  intro F z hz a
  cases hh:tagRead F with
  | none=>exact h F z (by simpa [Q,hh] using hz) a
  | some x=>rw [tag_sound F x hh];exact tag_unsat x a

theorem P_complete (old:Checker)(h:Complete old):Complete (P old):=by
  intro F hf ha
  cases hh:tagRead F with
  | none=>obtain ⟨z,hz⟩:=h F hf ha;exact ⟨z,by simpa [P,hh] using hz⟩
  | some x=>exact ⟨[],by simp [P,hh]⟩

theorem Q_complete (old R:Checker)(h:Complete old)(ht:∀x,∃z,R x z=true):
    Complete (Q old R):=by
  intro F hf ha
  cases hh:tagRead F with
  | none=>obtain ⟨z,hz⟩:=h F hf ha;exact ⟨z,by simpa [Q,hh] using hz⟩
  | some x=>obtain ⟨z,hz⟩:=ht x;exact ⟨z,by simpa [Q,hh] using hz⟩

-- The two explicit many-one search reductions. A solution of the
-- transfer (F,z) may be reused directly, without assuming arbitrary
-- equal-length or non-tag correctness.
def transferInput (x:Word):Word×Word:=(tagRaw x,[])
def searchInput (F:Word):Word:=(tagRead F).getD []
def transferOut (old:Checker)(F p y:Word):Word:=
  if (tagRead F).isSome then y else p

theorem P_tag (old:Checker)(x:Word):P old (tagRaw x) []=true:=by simp [P,tag_roundtrip]
theorem transfer_extract (old R:Checker)(x q:Word)(h:Q old R (transferInput x).1 q=true):R x q=true:=by
  simpa [transferInput,Q,tag_roundtrip] using h

theorem transfer_from_search (old R:Checker)(F p y:Word)
    (hp:P old F p=true)(hy:R (searchInput F) y=true):
    Q old R F (transferOut old F p y)=true:=by
  cases hh:tagRead F with
  | none=>simpa [P,Q,transferOut,hh] using hp
  | some x=>simpa [Q,searchInput,transferOut,hh] using hy

-- Size bound in either branch: the tagged branch can use its genuine
-- small R solution, the ordinary branch copies the supplied proof.
theorem transfer_length (old:Checker)(F p y:Word):
    (transferOut old F p y).length≤max p.length y.length:=by
  unfold transferOut
  split
  · exact Nat.le_max_right _ _
  · exact Nat.le_max_left _ _

theorem tag_encoded_length (x:Word):(tagRaw x).length=7+15*x.length:=by
  have hp (x:Word):
    (((x.map (fun b=>([⟨0,b⟩] : List Literal))).map encodeClause).flatten).length=15*x.length:=by
    induction x with
    | nil=>rfl
    | cons b x ih=>
      simp only [List.map_cons,List.flatten_cons,List.length_append,ih,List.length_cons]
      cases b <;> change 15+15*x.length=15*(x.length+1) <;> omega
  change (encodeClause [] ++ (((x.map (fun b=>([⟨0,b⟩]:List Literal))).map encodeClause).flatten) ++ [true]).length=_
  simp only [List.length_append,List.length_singleton,hp]
  change 6+15*x.length+1 = _
  omega

#print axioms tag_encoded_length
#print axioms tag_roundtrip
#print axioms tag_sound
#print axioms tag_unsat
#print axioms tag_injective
#print axioms P_sound
#print axioms Q_sound
#print axioms P_complete
#print axioms Q_complete
#print axioms P_tag
#print axioms transfer_extract
#print axioms transfer_from_search
#print axioms transfer_length
end Z2803
