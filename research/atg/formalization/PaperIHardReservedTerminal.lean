import PaperIHardReservedAppointments
import GuardedAdviceTerminalPullback
import PaperIOrdinaryVerifier

/-! Bring the genuine fair appointment in the same reserved-advice hull.
The remaining family interface is precisely actual represented pfx
CNF truth (initial/one-step/full missing), not an assumed SAT decision
or model of TD. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperII PaperI.Native PaperI.NativeFormula
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceAppointment
open ATG.GuardedAdviceTerminalPullback ATG.GuardedAdviceSeedModel
open PaperI.AppointmentFair PaperI.AppointmentSeed PaperI.TerminalAmbient
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 1000000

theorem reserved_input_pullback {X : Type} (G : AdviceSeed) (x : Nat→X)
    (P : X→Nat→Bits) (C : (hull G).Num→(hull G).Str)
    (hC : ∀ j,(emb G).str (C j)=ofStrings (fun i=>P (x i) (nr G (nName G j) i)))
    (j : (hull G).Num) (a : Nat→Nat) (ha : (emb G).num j=ofSeq a) :
    (emb G).str (C j)=ofStrings (fun i=>P (x i) (a i)) := by
  rw [hC]
  exact (str_seq_eq _ _).mpr ((num_represented G j a ha).mono (fun i hi=>by rw [hi]))

theorem reserved_hull_appointment {X : Type} (p : Nat) (H : Nat→Nat)
    (T host : X→Nat) (input : X→Bits) (metadata : X→List Nat) (r : Nat)
    (x : Nat→X) (ts : Nat→List Nat) (hm : ∀ i,(metadata (x i)).length=r)
    (P : X→Nat→Bits)
    (hsel : ∀ A : AProgram,∀ᶠ i in (U : Filter Nat),
      PaperI.TerminalAmbient.Selected listModel (fun j=>Yes listModel
        (sr (hardAdviceSeed p H host input metadata x ts) A i) (P (x i) j)) (T (x i))
        ((ts i).getD (slot (fun j=>support (codeAt j)) (Encodable.encode A)) 0))
    (B : AProgram) (hB : ∀ᶠ i in (U : Filter Nat),
      nr (hardAdviceSeed p H host input metadata x ts) B i=T (x i))
    (C : (hull (hardAdviceSeed p H host input metadata x ts)).Num→(hull (hardAdviceSeed p H host input metadata x ts)).Str)
    (hC : ∀ j,(emb (hardAdviceSeed p H host input metadata x ts)).str (C j)=
      ofStrings (fun i=>P (x i) (nr (hardAdviceSeed p H host input metadata x ts)
        (nName (hardAdviceSeed p H host input metadata x ts) j) i)))
    (A : (hull (hardAdviceSeed p H host input metadata x ts)).Str) :
    let G:=hardAdviceSeed p H host input metadata x ts
    ∃ z : (hull G).Num,PaperI.TerminalAmbient.Selected (hull G)
      (fun j=>Yes ambient ((emb G).str A) ((emb G).str (C j))) (namedNum G B) z := by
  dsimp only
  let G:=hardAdviceSeed p H host input metadata x ts
  let k:=slot (fun j=>support (codeAt j)) (Encodable.encode (sName G A))
  let t:=namedNum G (.advice (r+k))
  let u:=namedNum G (predProg (.advice (r+k)))
  let Tn:=namedNum G B
  have ha:=selected_los (sr G (sName G A)) (fun i j=>P (x i) j) (fun i=>T (x i))
    (fun i=>(ts i).getD k 0) (hsel (sName G A))
  have hA : sDen G (sName G A)=(emb G).str A := sName_den G A
  have hT : (emb G).num Tn=ofSeq (fun i=>T (x i)) := (seq_eq _ _).mpr hB
  have ht : (emb G).num t=ofSeq (fun i=>(ts i).getD k 0) := by
    exact (seq_eq _ _).mpr (Filter.Eventually.of_forall (reserved_named_appointment p H host input metadata r x ts hm k))
  have hu : (emb G).num u=ofSeq (fun i=>(ts i).getD k 0-1) := by
    rw [pred_named]
    exact (seq_eq _ _).mpr (Filter.Eventually.of_forall fun i=>by
      rw [reserved_named_appointment p H host input metadata r x ts hm k i])
  have hz : (emb G).num (hull G).zero=ofSeq (fun _=>0) := rfl
  have hc0 := reserved_input_pullback G x P C hC (hull G).zero _ hz
  have hcT := reserved_input_pullback G x P C hC Tn _ hT
  have hct := reserved_input_pullback G x P C hC t _ ht
  have hcu := reserved_input_pullback G x P C hC u _ hu
  change AmbientSelected (sDen G (sName G A)) _ _ _ _ _ _ _ at ha
  unfold AmbientSelected at ha
  rw [hA,←hc0,←hcT,←hcu,←hct,←hT,←ht,←hu] at ha
  refine ⟨t,?_⟩
  rcases ha with ha|ha|ha
  · exact Or.inl ⟨Subtype.ext ha.1,ha.2⟩
  · exact Or.inr (Or.inl ⟨Subtype.ext ha.1,ha.2⟩)
  · exact Or.inr (Or.inr ⟨u,Subtype.ext ha.1,ha.2.1,ha.2.2⟩)

theorem reserved_refute_ordinary (G : AdviceSeed) (C : (hull G).Num→(hull G).Str)
    (T : (hull G).Num)
    (hvalid : ∀ j,(hull G).le j T→RawValidI (hull G) (C j))
    (hinit : OrdinarySatI (hull G) (C (hull G).zero))
    (hmiss : ¬OrdinarySatI (hull G) (C T))
    (hext : ∀ j,(hull G).le ((hull G).add j (hull G).one) T→
      OrdinarySatI (hull G) (C j)→OrdinarySatI (hull G) (C ((hull G).add j (hull G).one)))
    (hsel : ∀ A : (hull G).Str,∃ t : (hull G).Num,PaperI.TerminalAmbient.Selected (hull G)
      (fun j=>Yes ambient ((emb G).str A) ((emb G).str (C j))) T t)
    (ν : NEnv (hull G)) (s : SEnv (hull G)) :
    ¬Holds (hull G) ν s OrdinaryUDecFormula ∧ ¬Holds (hull G) ν s OrdinaryTDecFormula := by
  have HV := actual_satisfies_V0 G
  have hU : ¬Holds (hull G) ν s OrdinaryUDecFormula := by
    intro h
    obtain ⟨A,hA,hD⟩:=(OrdinaryUDecFormula_sem _ HV ν s).mp h
    obtain ⟨t,ht⟩:=hsel A
    have hzero : (hull G).le (hull G).zero T := by
      obtain ⟨b,hb⟩:=Quotient.exists_rep T.val
      change leM (ofSeq (fun _=>0)) T.val
      rw [←hb]
      exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun _=>Nat.zero_le _)
    have hpred (j : (hull G).Num) (hj : (hull G).le ((hull G).add j (hull G).one) T) : (hull G).le j T := by
      change leM (addM j.val ambient.one) T.val at hj
      change leM j.val T.val
      obtain ⟨a,ha⟩:=Quotient.exists_rep j.val
      obtain ⟨b,hb⟩:=Quotient.exists_rep T.val
      rw [←ha,←hb] at hj ⊢
      change leM (addM (ofSeq a) (ofSeq fun _=>1)) (ofSeq b) at hj
      rw [addM_seq] at hj
      exact (leM_seq _ _).mpr ((leM_seq _ _).mp hj |>.mono fun i hi=>by omega)
    apply appointment_contradiction (emb G) ((emb G).finite_selector_suffices _ (actual_selector_closed G))
      A C (fun j=>OrdinarySatI (hull G) (C j)) T t hinit hmiss hext _ hzero hpred ht
    intro j hj
    rcases hD (C j) (hvalid j hj) with ⟨hy,hs⟩|⟨hn,hs⟩
    · exact ⟨true,(terminalI_verdictI _ true _ _).mp hy,by simp [hs]⟩
    · exact ⟨false,(terminalI_verdictI _ false _ _).mp hn,
        ⟨fun h=>False.elim (Bool.false_ne_true h),fun h=>False.elim (hs h)⟩⟩
  exact ⟨hU,fun h=>hU (ordinary_TDec_UDec _ HV ν s h)⟩

#print axioms reserved_input_pullback
#print axioms reserved_hull_appointment
#print axioms reserved_refute_ordinary
end
end PaperI.HardNative
