import GuardedAdviceModClosure

/-! Pull back each genuine ambient appointment into the concrete advice
hull, including its represented predecessor. The terminal contradiction
is now conditional ONLY on the represented actual CNF compiler/SAT
equivalence and its source equality, not on an abstract hull. -/
namespace ATG.GuardedAdviceTerminalPullback
open ATG.TwoSorted ATG.BoundedSelectorEval ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceAppointment
open ATG.GuardedAdviceSeedModel ATG.GuardedAdviceModClosure
open PaperI.Native PaperI.NativeFormula PaperI.AppointmentFair PaperI.AppointmentSeed PaperI.TerminalAmbient
open ATG.CoordinateResourcePrograms (Value getN getS getNS getSS numEnv strEnv)
noncomputable section

def predProg (t : AProgram) : AProgram :=
  .select (.var 0) (.eq (.add (.var 0) .one) (.var 1)) (.consN t .nilN) .nilS

theorem predProg_run (G : AdviceSeed) (t : AProgram) (i : Nat) :
    nr G (predProg t) i=nr G t i-1 := by
  let a:=nr G t i
  change select (.var 0) (.eq (.add (.var 0) .one) (.var 1))
    (numEnv (Value.nums [a])) (strEnv (Value.strs []))=a-1
  apply (select_min_or_default _ _ _ _ _).mpr
  by_cases h:a=0
  · right
    refine ⟨by omega,?_⟩
    rintro ⟨b,hb,he⟩
    change (show Nat from b)+1=a at he
    omega
  · left
    refine ⟨?_,?_,?_⟩
    · change a-1≤a;omega
    · change a-1+1=a;omega
    · intro j hj x
      change (show Nat from j) < a-1 at hj
      change (show Nat from j)+1=a at x
      omega

theorem pred_named (G : AdviceSeed) (t : AProgram) :
    (emb G).num (namedNum G (predProg t))=ofSeq (fun i=>nr G t i-1) := by
  change ofSeq (nr G (predProg t))=_
  exact (seq_eq _ _).mpr (Filter.Eventually.of_forall (predProg_run G t))

theorem num_represented (G : AdviceSeed) (t : (hull G).Num) (a : Nat→Nat)
    (h : (emb G).num t=ofSeq a) : ∀ᶠ i in (U : Filter Nat), nr G (nName G t) i=a i := by
  apply (seq_eq _ _).mp
  exact (nName_den G t).trans h

theorem input_pullback {B q : Nat} (G : AdviceSeed) (x : Nat→Gen B q)
    (P : Gen B q→Nat→Bits) (C : (hull G).Num→(hull G).Str)
    (hC : ∀ j,(emb G).str (C j)=ofStrings (fun i=>P (x i) (nr G (nName G j) i)))
    (j : (hull G).Num) (a : Nat→Nat) (ha : (emb G).num j=ofSeq a) :
    (emb G).str (C j)=ofStrings (fun i=>P (x i) (a i)) := by
  rw [hC]
  exact (str_seq_eq _ _).mpr ((num_represented G j a ha).mono (fun i hi=>by rw [hi]))

theorem hull_appointment (p L : Nat) (H : Nat→Nat) {B q : Nat}
    (x : Nat→Gen B q) (ts : Nat→List Nat) (P : Gen B q→Nat→Bits)
    (hsel : ∀ j,∀ᶠ i in (U : Filter Nat),
      PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
        (GuardedAdviceAppointment.evalTerm p L H j (x i) ((ts i).take (support (codeAt j)))) (P (x i) a))
        (time (x i)) ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0))
    (hb : 1≤B) (hBL : B<L) (hx : ∀ i,i≤budget (x i))
    (C : (hull (seed p L H x ts)).Num→(hull (seed p L H x ts)).Str)
    (hC : ∀ j,(emb (seed p L H x ts)).str (C j)=
      ofStrings (fun i=>P (x i) (nr (seed p L H x ts) (nName (seed p L H x ts) j) i)))
    (A : (hull (seed p L H x ts)).Str) :
    let G := seed p L H x ts
    ∃ t : (hull G).Num,
      PaperI.TerminalAmbient.Selected (hull G)
        (fun j=>Yes ambient ((emb G).str A) ((emb G).str (C j)))
        (namedNum G (tProg B L q)) t := by
  dsimp only
  let G := seed p L H x ts
  let j := Encodable.encode (sName G A)
  let k := slot (fun j=>support (codeAt j)) j
  let t := namedNum G (.advice k)
  let u := namedNum G (predProg (.advice k))
  let T := namedNum G (tProg B L q)
  have ha := seed_ambient_appointment p L H x ts P hsel (sName G A)
  dsimp only at ha
  have hA : sDen G (sName G A)=(emb G).str A := sName_den G A
  have hT : (emb G).num T=ofSeq (fun i=>time (x i)) :=
    (seq_eq _ _).mpr (tProg_eventual p L H x ts hb hBL hx)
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
theorem actual_terminal_refutation (p L : Nat) (H : Nat→Nat) {B q : Nat} (hq : 0<q)
    (x : Nat→Gen B q) (ts : Nat→List Nat) (P : Gen B q→Nat→Bits)
    (hb : 1≤B) (hBL : B<L) (hx : ∀ i,i≤budget (x i))
    (hfail : ∀ j,∀ᶠ i in (U : Filter Nat),avoid p L H j (x i) (fun m=>(ts i).getD m 0))
    (hsel : ∀ j,∀ᶠ i in (U : Filter Nat),
      PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
        (GuardedAdviceAppointment.evalTerm p L H j (x i) ((ts i).take (support (codeAt j)))) (P (x i) a))
        (time (x i)) ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0))
    (C : (hull (seed p L H x ts)).Num→(hull (seed p L H x ts)).Str)
    (hC : ∀ j,(emb (seed p L H x ts)).str (C j)=
      ofStrings (fun i=>P (x i) (nr (seed p L H x ts) (nName (seed p L H x ts) j) i))) :
    let G := seed p L H x ts
    ¬∃ A : (hull G).Str,∀ j, (hull G).le j (namedNum G (tProg B L q))→
      ∃ v,Verdict (hull G) A (C j) v ∧ (v=true↔MPrefix G q j) := by
  dsimp only
  rintro ⟨A,hcorrect⟩
  let G := seed p L H x ts
  let T := namedNum G (tProg B L q)
  let r := namedNum G (rProg B L q)
  obtain ⟨t,ht⟩ := hull_appointment p L H x ts P hsel hb hBL hx C hC A
  have hrT : (hull G).le r T := by
    change leM (ofSeq (nr G (rProg B L q))) (ofSeq (nr G (tProg B L q)))
    apply (leM_seq _ _).mpr
    apply ((rProg_eventual p L H x ts hb hBL hx).and (tProg_eventual p L H x ts hb hBL hx)).mono
    intro i hi
    rw [hi.1,hi.2]
    unfold time GuardedAdviceEncoding.T
    omega
  have hmiss : ¬MPrefix G q T := fun h=>
    seed_omission p L H hq x ts hb hBL hx hfail (trunc_represented G q hq r T hrT h)
  have hzero : (hull G).le (hull G).zero T := by
    change leM (ofSeq fun _=>0) (ofSeq (nr G (tProg B L q)))
    exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun _=>Nat.zero_le _)
  have hpred (u : (hull G).Num) (hu : (hull G).le ((hull G).add u (hull G).one) T) :
      (hull G).le u T := by
    change leM (addM u.val ambient.one) T.val at hu
    change leM u.val T.val
    obtain ⟨a,ha⟩ := Quotient.exists_rep u.val
    rw [←ha] at hu ⊢
    change leM (addM (ofSeq a) (ofSeq fun _=>1)) (ofSeq (nr G (tProg B L q))) at hu
    rw [addM_seq] at hu
    exact (leM_seq _ _).mpr ((leM_seq _ _).mp hu |>.mono fun i hi=>by omega)
  exact appointment_contradiction (emb G) ((emb G).finite_selector_suffices _ (actual_selector_closed G))
    A C (MPrefix G q) T t (zero_represented G q hq) hmiss
    (fun u _=>next_represented G q hq u) hcorrect hzero hpred ht

#print axioms predProg_run
#print axioms pred_named
#print axioms num_represented
#print axioms input_pullback
#print axioms hull_appointment
#print axioms actual_terminal_refutation
end
end ATG.GuardedAdviceTerminalPullback
