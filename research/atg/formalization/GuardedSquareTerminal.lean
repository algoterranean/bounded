import GuardedSquareSeed
namespace ATG.GuardedSquareSeed
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.BoundedSelectorEval
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceSeedModel
open ATG.GuardedAdviceAppointment ATG.GuardedAdviceEncoding
open ATG.GuardedAdviceModClosure ATG.GuardedAdviceTerminalPullback ATG.GuardedModuloCompiler
open ATGPaperIIIModTheory
open PaperI.Native PaperI.NativeFormula PaperI.AppointmentFair PaperI.AppointmentSeed PaperI.TerminalAmbient
open PaperI.ActualDecisionSyntax
noncomputable section
set_option maxHeartbeats 1000000
theorem sq_hull_appointment (p : Nat) (H : Nat→Nat) {q : Nat}
    (x : Nat→SGen q) (ts : Nat→List Nat) (P : SGen q→Nat→Bits)
    (hsel : ∀ j,∀ᶠ i in (U : Filter Nat),
      PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
        (sqEval p H j (x i) ((ts i).take (support (codeAt j)))) (P (x i) a))
        (time (x i)) ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0))
    (hx : ∀ i,i≤budget (x i))
    (C : (hull (sqSeed p H x ts)).Num→(hull (sqSeed p H x ts)).Str)
    (hC : ∀ j,(emb (sqSeed p H x ts)).str (C j)=
      ofStrings (fun i=>P (x i) (nr (sqSeed p H x ts) (nName (sqSeed p H x ts) j) i)))
    (A : (hull (sqSeed p H x ts)).Str) :
    let G := sqSeed p H x ts
    ∃ t : (hull G).Num,
      PaperI.TerminalAmbient.Selected (hull G)
        (fun j=>Yes ambient ((emb G).str A) ((emb G).str (C j)))
        (namedNum G (sqTProg q)) t := by
  dsimp only
  let G := sqSeed p H x ts
  let j := Encodable.encode (sName G A)
  let k := slot (fun j=>support (codeAt j)) j
  let t := namedNum G (.advice k)
  let u := namedNum G (predProg (.advice k))
  let T := namedNum G (sqTProg q)
  have ha := sq_ambient_appointment p H x ts P hsel (sName G A)
  dsimp only at ha
  have hA : sDen G (sName G A)=(emb G).str A := sName_den G A
  have hT : (emb G).num T=ofSeq (fun i=>time (x i)) :=
    (seq_eq _ _).mpr (sqT_eventual p H x ts hx)
  have ht : (emb G).num t=ofSeq (fun i=>(ts i).getD k 0) := named_advice G k
  have hu : (emb G).num u=ofSeq (fun i=>(ts i).getD k 0-1) := pred_named G (.advice k)
  have hz : (emb G).num (hull G).zero=ofSeq (fun _=>0) := rfl
  have hc0 := input_pullback G x P C hC (hull G).zero _ hz
  have hcT := input_pullback G x P C hC T _ hT
  have hct := input_pullback G x P C hC t _ ht
  have hcu := input_pullback G x P C hC u _ hu
  change AmbientSelected (sDen G (sName G A)) _ _ _ _ _ _ _ at ha
  unfold AmbientSelected at ha
  rw [hA,←hc0,←hcT,←hcu,←hct,←hT,←ht,←hu] at ha
  refine ⟨t,?_⟩
  rcases ha with ha|ha|ha
  · exact Or.inl ⟨Subtype.ext ha.1,ha.2⟩
  · exact Or.inr (Or.inl ⟨Subtype.ext ha.1,ha.2⟩)
  · exact Or.inr (Or.inr ⟨u,Subtype.ext ha.1,ha.2.1,ha.2.2⟩)

/-- Concrete refutation of every actual candidate's uniform total correct
terminal decision on the represented prefix CNF family. The only
remaining premise is the compiler equivalence to the genuine prefix
witness predicate in this actual hull. -/
theorem sq_terminal_refutation (p : Nat) (H : Nat→Nat) {q : Nat} (hq : 0<q)
    (x : Nat→SGen q) (ts : Nat→List Nat) (P : SGen q→Nat→Bits)
    (hx : ∀ i,i≤budget (x i))
    (hfail : ∀ j,∀ᶠ i in (U : Filter Nat),sqAvoid p H j (x i) (fun m=>(ts i).getD m 0))
    (hsel : ∀ j,∀ᶠ i in (U : Filter Nat),
      PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
        (sqEval p H j (x i) ((ts i).take (support (codeAt j)))) (P (x i) a))
        (time (x i)) ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0))
    (C : (hull (sqSeed p H x ts)).Num→(hull (sqSeed p H x ts)).Str)
    (hC : ∀ j,(emb (sqSeed p H x ts)).str (C j)=
      ofStrings (fun i=>P (x i) (nr (sqSeed p H x ts) (nName (sqSeed p H x ts) j) i))) :
    let G := sqSeed p H x ts
    ¬∃ A : (hull G).Str,∀ j, (hull G).le j (namedNum G (sqTProg q))→
      ∃ v,Verdict (hull G) A (C j) v ∧ (v=true↔MPrefix G q j) := by
  dsimp only
  rintro ⟨A,hcorrect⟩
  let G := sqSeed p H x ts
  let T := namedNum G (sqTProg q)
  let r := namedNum G (sqRProg q)
  obtain ⟨t,ht⟩ := sq_hull_appointment p H x ts P hsel hx C hC A
  have hrT : (hull G).le r T := by
    change leM (ofSeq (nr G (sqRProg q))) (ofSeq (nr G (sqTProg q)))
    apply (leM_seq _ _).mpr
    apply ((sqR_eventual p H x ts hx).and (sqT_eventual p H x ts hx)).mono
    intro i hi
    rw [hi.1,hi.2]
    unfold time GuardedAdviceEncoding.T
    omega
  have hmiss : ¬MPrefix G q T := fun h=>
    sq_omission p H hq x ts hx hfail (trunc_represented G q hq r T hrT h)
  have hzero : (hull G).le (hull G).zero T := by
    change leM (ofSeq fun _=>0) (ofSeq (nr G (sqTProg q)))
    exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun _=>Nat.zero_le _)
  have hpred (u : (hull G).Num) (hu : (hull G).le ((hull G).add u (hull G).one) T) :
      (hull G).le u T := by
    change leM (addM u.val ambient.one) T.val at hu
    change leM u.val T.val
    obtain ⟨a,ha⟩ := Quotient.exists_rep u.val
    rw [←ha] at hu ⊢
    change leM (addM (ofSeq a) (ofSeq fun _=>1)) (ofSeq (nr G (sqTProg q))) at hu
    rw [addM_seq] at hu
    exact (leM_seq _ _).mpr ((leM_seq _ _).mp hu |>.mono fun i hi=>by omega)
  exact appointment_contradiction (emb G) ((emb G).finite_selector_suffices _ (actual_selector_closed G))
    A C (MPrefix G q) T t (zero_represented G q hq) hmiss
    (fun u _=>next_represented G q hq u) hcorrect hzero hpred ht


/-- Genuine actual raw family, with the same verified common compiler,
in the polynomial-host advice hull. -/
theorem sq_raw_terminal_nonexistence (p : Nat) (H : Nat→Nat) {q : Nat} (hq : 0<q)
    (x : Nat→SGen q) (ts : Nat→List Nat) (hx : ∀ i,i≤budget (x i))
    (hfail : ∀ j,∀ᶠ i in (U : Filter Nat),sqAvoid p H j (x i) (fun m=>(ts i).getD m 0))
    (hsel : ∀ j,∀ᶠ i in (U : Filter Nat),
      PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
        (sqEval p H j (x i) ((ts i).take (support (codeAt j)))) (standardFamily (x i) a))
        (time (x i)) ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0)) :
    let G:=sqSeed p H x ts
    ¬∃ E : (hull G).Str, ∀ j,(hull G).le j (namedNum G (sqTProg q))→
      ∃ v,Verdict (hull G) E (prefixFamily G q j) v ∧
        (v=true↔∃ A : (hull G).Str, Eval (hull G) (fun _=>j)
          (PaperI.PrefixVerifier.rawInputs (hull G) (prefixFamily G q j) A) PaperI.PrefixVerifier.actualRawVerifierFormula) := by
  dsimp only
  rintro ⟨E,hE⟩
  have hc : ∀ j,(emb (sqSeed p H x ts)).str (prefixFamily (sqSeed p H x ts) q j)=
    ofStrings (fun i=>standardFamily (x i) (nr (sqSeed p H x ts) (nName (sqSeed p H x ts) j) i)) :=
    fun j=>actualRaw_coordinates _ _ _
  exact sq_terminal_refutation p H hq x ts standardFamily hx hfail hsel
    (prefixFamily (sqSeed p H x ts) q) hc
    ⟨E,fun j hj=>by obtain ⟨v,hv,hc⟩:=hE j hj;exact ⟨v,hv,hc.trans (prefixFamily_sat _ _ _)⟩⟩

/-- Actual square-scale countermodel from the sole finite source avoidance
obligation. The next module discharges it by the arbitrary-subpower cap. -/
theorem square_countermodel (p q : Nat) (hq : 0<q) (H : Nat→Nat) (hf : SquareFinite p q H) :
    ∃ x : Nat→SGen q,∃ ts : Nat→List Nat,
      (∀ i,i≤budget (x i)) ∧ (∀ i j,(ts i).getD j 0≤time (x i)) ∧
      let G:=sqSeed p H x ts
      (∀ n s, ¬Holds (hull G) n s UDecFormula) ∧
      (∀ n s, ¬Holds (hull G) n s TDecFormula) := by
  obtain ⟨x,ts,hx,_,ha,hfail,hsel⟩:=sq_genuine_seed p q H hf (standardFamily (B:=1) (q:=q))
  let G:=sqSeed p H x ts
  refine ⟨x,ts,hx,ha,?_,?_⟩
  · intro n s
    exact UDec_refute_familyI (hull G) (actual_satisfies_V0 G) (prefixFamily G q) (namedNum G (sqTProg q))
      (fun j _=>mCompiler_valid _ (actual_satisfies_V0 G) q j (inputStr G))
      (sq_raw_terminal_nonexistence p H hq x ts hx hfail hsel) n s
  · intro n s
    exact TDec_refute_familyI (hull G) (actual_satisfies_V0 G) (prefixFamily G q) (namedNum G (sqTProg q))
      (fun j _=>mCompiler_valid _ (actual_satisfies_V0 G) q j (inputStr G))
      (sq_raw_terminal_nonexistence p H hq x ts hx hfail hsel) n s

#print axioms sq_hull_appointment
#print axioms sq_terminal_refutation
#print axioms sq_raw_terminal_nonexistence
#print axioms square_countermodel
end
end ATG.GuardedSquareSeed
