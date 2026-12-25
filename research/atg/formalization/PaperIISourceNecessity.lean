import PaperIISourceQuotient
/-! Converse coordinate argument. A real all-input terminal-correct model
supplies actual negative certificates. Their bounded Boolean checker is
explicit on the literal supplied data, with unary elapsed length.
No ordinary FP adequacy/compilation theorem is assumed as a conclusion. -/
namespace ATG.PaperII.SourceNecessity
open PaperI.Native ATG.PaperII ATG.PaperII.Loader
open ATG.PaperII.SourceModel ATG.PaperII.CanonicalRecords ATG.PaperII.CanonicalBounded
open ATG.PaperII.SaturatedSourceHull ATG.PaperII.RawParser ATG.PaperII.DynamicLCC
abbrev Bits := PaperI.Native.Bits

def checkNegativeData (A : Code) (d : Nat) (F : Bits) (t : Nat) (z w : Bits) : Bool :=
  decide (0<d) && decide (0<t) &&
  checkPackedTrace .decision (markedCode .decision A) (mark F) t z &&
  checkPackedClock (F.length+2) t d w &&
  (List.range t).all (fun j=>decide (((records A F t).getD j (initial .decision (some A) t)).state<A.q)) &&
  decide (((records A F t).getD t (initial .decision (some A) t)).state=A.q+1)

theorem negative_data_exact (A : Code) (d : Nat) (F : Bits) (t : Nat) (z w : Bits) :
    checkNegativeData A d F t z w=true ↔ NativeVerdict A d F t z w false := by
  unfold checkNegativeData NativeVerdict
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range, Bool.false_eq_true,
    ↓reduceIte]
  constructor
  · rintro ⟨⟨⟨⟨⟨hd,ht⟩,hz⟩,hw⟩,hl⟩,hno⟩
    have hc:=packedClock_sound (b:=F.length+2) (τ:=t) (d:=d) (by omega) (by omega) hw
    have hterm:(∃ W,Term A F d t (records A F t) W):=
      (term_clock_exact A F d t _).mpr ⟨hd,⟨(checkRows_exact _ _ _ _ _).mp (records_check A F t),
        ht,hl,Or.inr hno⟩,hc⟩
    exact ⟨hterm,hz,hw,hno⟩
  · rintro ⟨⟨W,hT⟩,hz,hw,hno⟩
    exact ⟨⟨⟨⟨⟨hT.1,hT.2.1.2.1⟩,hz⟩,hw⟩,hT.2.1.2.2.1⟩,hno⟩

def certificate (t : Nat) (z w : Bits) : Bits :=
  pairEncode (List.replicate t true) (pairEncode z w)

def negativeCheck (A : Code) (d : Nat) (F c : Bits) : Bool :=
  match readPair c with
  | some (unary,zw) =>
    if unary.all id then
      match readPair zw with
      | some (z,w) => checkNegativeData A d F unary.length z w
      | none => false
    else false
  | none=>false

theorem certificate_length (t : Nat) (z w : Bits) :
    (certificate t z w).length=2*t+2*z.length+w.length+4 := by
  simp [certificate,pairEncode]
  omega

theorem negative_certificate_exact (A : Code) (d : Nat) (F : Bits) (t : Nat) (z w : Bits) :
    negativeCheck A d F (certificate t z w)=true ↔ NativeVerdict A d F t z w false := by
  unfold negativeCheck certificate
  rw [readPair_complete]
  have hu:(List.replicate t true).all id=true:=by simp
  simp [hu,readPair_complete,negative_data_exact]

theorem negative_sound (A : Code) (d : Nat) (F c : Bits)
    (h:negativeCheck A d F c=true) : ∃ t z w,NativeVerdict A d F t z w false := by
  unfold negativeCheck at h
  cases hc:readPair c with
  | none => simp [hc] at h
  | some p =>
    obtain ⟨unary,zw⟩:=p
    rw [hc] at h
    by_cases hu:unary.all id=true
    · simp only [hu,if_true] at h
      cases hz:readPair zw with
      | none=>simp [hz] at h
      | some p =>
        obtain ⟨z,w⟩:=p
        rw [hz] at h
        exact ⟨unary.length,z,w,(negative_data_exact _ _ _ _ _ _).mp h⟩
    · simp [hu] at h

/-- First terminal uniqueness from actual canonical finite simulation at
the common bound, not an assumed consistency of verdict labels. -/
theorem native_verdict_disjoint (A : Code) (d e : Nat) (F : Bits) (t s : Nat)
    (z w v c : Bits) (hA:Legal .decision A)
    (hy:NativeVerdict A d F t z w true) (hn:NativeVerdict A e F s v c false) : False := by
  obtain ⟨⟨W,hT⟩,_,_,hy⟩:=hy
  obtain ⟨⟨V,hS⟩,_,_,hn⟩:=hn
  have h1:=boundedTime_exact A F (max t s) d t _ W hA hT (Nat.le_max_left _ _)
  have h2:=boundedTime_exact A F (max t s) e s _ V hA hS (Nat.le_max_right _ _)
  have he:=h1.symm.trans h2
  subst s
  change ((records A F t).getD t (initial .decision (some A) t)).state=A.q at hy
  change ((records A F t).getD t (initial .decision (some A) t)).state=A.q+1 at hn
  rw [hy] at hn
  omega

def derivedR (A : Bits→Code) (d : Bits→Nat) (x F c : Bits) : Bool :=
  negativeCheck (A x) (d x) F c

/-- Term totality gives LCC provided the two enumerations have the same
represented words and the actual finite encoding of supplied terminal
records is closed. This is the separate converse to saturated_total. -/
theorem hull_necessity (U : Large Bits) (g h : Nat→Routine)
    (hh:∀ j,Represented U g (value (h j)))
    (hg:∀ j,Represented U h (value (g j)))
    (hPack:∀ (t : Bits→Nat) (z w : Bits→Bits),
      RepresentedNat U g t→Represented U g z→Represented U g w→
      Represented U h (fun x=>certificate (t x) (z x) (w x)))
    (htotal:HullTotal U g) :
    ∃ A d,Represented U g (fun x=>markedCode .decision (A x)) ∧ RepresentedNat U g d ∧
      LCC U (fun j x=>value (g j) x) (fun j x=>value (h j) x) rawV (derivedR A d) := by
  obtain ⟨A,d,hA,hd,hL,hpos,hT⟩:=htotal
  refine ⟨A,d,hA,hd,?_,?_⟩
  · intro i j l
    have hsplit:U.mem (fun x=>
      (rawV (value (g i) x) (value (h j) x)=true ∧ derivedR A d x (value (g i) x) (value (h l) x)=true) ∨
      ¬(rawV (value (g i) x) (value (h j) x)=true ∧ derivedR A d x (value (g i) x) (value (h l) x)=true)):=
      U.mono (fun _ _=>Classical.em _) U.whole
    rcases U.split hsplit with hconf | hsafe
    · exfalso
      have hSat:HullSAT U g (value (g i)):=
        ⟨value (h j),hh j,U.mono (fun _ h=>h.1) hconf⟩
      obtain ⟨t,z,w,b,ht,hz,hw,hv,hb⟩:=hT (value (g i)) (rep_source _ _ _)
      have he:=hb.mpr hSat
      subst b
      apply U.proper
      apply U.mono _ (U.inter hL (U.inter hv hconf))
      intro x hx
      obtain ⟨s,v,c,hn⟩:=negative_sound _ _ _ _ hx.2.2.2
      exact native_verdict_disjoint _ _ _ _ _ _ _ _ _ _ hx.1 hx.2.1 hn
    · exact hsafe
  · intro i
    obtain ⟨t,z,w,b,ht,hz,hw,hv,hb⟩:=hT (value (g i)) (rep_source _ _ _)
    cases b
    · obtain ⟨l,hl⟩:=hPack t z w ht hz hw
      refine ⟨l,l,?_⟩
      apply U.mono _ (U.inter hl hv)
      intro x hx
      right
      change negativeCheck (A x) (d x) (value (g i) x) (value (h l) x)=true
      rw [←hx.1]
      exact (negative_certificate_exact _ _ _ _ _ _).mpr hx.2
    · obtain ⟨j,hj⟩:=(sats_source U g h hh hg i).mp (hb.mp rfl)
      exact ⟨j,j,U.mono (fun _ hx=>Or.inl hx) hj⟩

#print axioms negative_data_exact
#print axioms certificate_length
#print axioms negative_certificate_exact
#print axioms negative_sound
#print axioms native_verdict_disjoint
#print axioms hull_necessity
end ATG.PaperII.SourceNecessity
