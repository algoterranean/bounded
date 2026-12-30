import PhysicalCharge
namespace ATG.PaperII.FixedMachine2734
open ThresholdPad2726 PCMEnum PCMClocked PCMPayload PCMSizeSynthesis ConePack
open PCMCheckerWord (encodeCert decodeCert decodeCert_complete)

def safe (r:Routine)(p:Word):Prop :=
  ∀ F c w,accepts r p F c=true→RawParser.verify F w=false

def complete (K:Nat)(r:Routine)(p:Word):Prop :=
  ∀ F,(RawParser.parse F).isSome=true→Unsat F→
    ∃ c,c.length≤budget K p F ∧ accepts r p F c=true

/-- Functional refutation system, output raw UNSAT rather than its
ordinary TAUT negation. A malformed proof returns fixed contradiction. -/
def refuteOut (K:Nat)(r:Routine)(p z:Word):Word :=
  match decode z with
  | some [F,c] =>
    if (RawParser.parse F).isSome && c.length≤budget K p F && accepts r p F c then F
    else encodeCNF [[]]
  | _=>encodeCNF [[]]

theorem refuteOut_sound (K:Nat)(r:Routine)(p:Word)(hs:safe r p)(z:Word):
    (RawParser.parse (refuteOut K r p z)).isSome=true ∧ Unsat (refuteOut K r p z) := by
  have fallback:(RawParser.parse (encodeCNF [[]])).isSome=true ∧ Unsat (encodeCNF [[]]) :=
    ⟨by rw [RawParser.parse_complete];rfl,tiny_unsat⟩
  unfold refuteOut
  cases hd:decode z with
  | none=>simpa [hd] using fallback
  | some L=>
    cases L with
    | nil=>simpa [hd] using fallback
    | cons F L=>
      cases L with
      | nil=>simpa [hd] using fallback
      | cons c L=>
        cases L with
        | cons a L=>simpa [hd] using fallback
        | nil=>
          dsimp only
          split
          · rename_i h
            simp only [Bool.and_eq_true,decide_eq_true_eq] at h
            exact ⟨h.1.1,fun w=>hs F c w h.2⟩
          · exact fallback

theorem refuteOut_onto (K:Nat)(r:Routine)(p:Word)(hc:complete K r p)
    (F:Word)(hf:(RawParser.parse F).isSome=true)(hu:Unsat F):
    ∃ z,refuteOut K r p z=F ∧ z.length≤2*(F.length+budget K p F)+5 := by
  obtain ⟨c,hc,ha⟩:=hc F hf hu
  refine ⟨encode [F,c],?_ ,?_⟩
  · simp [refuteOut,decode_complete,hf,hc,ha]
  · rw [encode_exact];simp;omega

theorem refuteOut_fixed (K:Nat)(r:Routine)(p:Word)(hc:complete K r p):
    ∃ J,∀ F,(RawParser.parse F).isSome=true→Unsat F→
      ∃ z,refuteOut K r p z=F ∧ z.length≤(p.length+F.length+2)^J := by
  let bd:=fun B:Nat=>2*(B+B^K)+5
  have hB:PB bd:=pb_add (pb_mul (pb_const 2) (pb_add pb_id (pb_pow pb_id K))) (pb_const 5)
  obtain ⟨J,hJ⟩:=hB
  refine ⟨J,?_⟩
  intro F hf hu
  obtain ⟨z,hz,hl⟩:=refuteOut_onto _ _ _ hc F hf hu
  let B:=p.length+F.length+2
  have hh:2≤B:=by simp [B]
  have hb:z.length≤bd B:=by unfold bd;change z.length≤2*(B+budget K p F)+5; have he:B=p.length+F.length+2:=rfl;omega
  exact ⟨z,hz,Nat.le_trans hb (hJ B hh)⟩

def outputInput (p z:Word):Word:=encode [p,z]
def outputRecord (t:Routine)(p z:Word):Word :=
  encodeCert (searchProduce t (outputInput p z))

def outputHistory (t:Routine)(p z c:Word):Option Word:=do
  let cert←decodeCert c
  searchCert t (outputInput p z) cert

theorem outputHistory_exact (t:Routine)(p z:Word):
    outputHistory t p z (outputRecord t p z)=some (searchValue t (outputInput p z)):=by
  simp [outputHistory,outputRecord,decodeCert_complete,searchProduce_exact,Bind.bind,Option.bind]

theorem outputHistory_sound (t:Routine)(p z c T:Word)
    (h:outputHistory t p z c=some T):
    searchValue t (outputInput p z)=T := by
  unfold outputHistory at h
  cases hc:decodeCert c with
  | none=>simp [hc,Bind.bind,Option.bind] at h
  | some cert=>exact searchCert_sound (by simpa [hc,Bind.bind,Option.bind] using h)

theorem outputHistory_bound (t:Routine):
    ∃ J,∀ p z,(outputRecord t p z).length≤(p.length+z.length+2)^J := by
  let I:=fun B:Nat=>2*B+5
  have hp:PB I:=pb_add (pb_mul (pb_const 2) pb_id) (pb_const 5)
  obtain ⟨J,hJ⟩:=pb_certBudget t.code.length t.degree I hp
  refine ⟨J,?_⟩
  intro p z
  let B:=p.length+z.length+2
  have hB:2≤B:=by simp [B]
  have hI:(outputInput p z).length≤I B:=by
    simp [outputInput,encode_exact,I,B];omega
  have hb:=certBudget_bound .search t.code (outputInput p z) t.degree t.code.length (I B) t.degree (Nat.le_refl _) hI (Nat.le_refl _)
  unfold outputRecord searchProduce
  exact Nat.le_trans hb (hJ B hB)

#print axioms refuteOut_sound
#print axioms refuteOut_onto
#print axioms refuteOut_fixed
#print axioms outputHistory_exact
#print axioms outputHistory_sound
#print axioms outputHistory_bound
end ATG.PaperII.FixedMachine2734
