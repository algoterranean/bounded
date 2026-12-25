import PaperIIIHaltingPRRepresent
import PaperIIIActualKCompactEffectivity

set_option maxHeartbeats 4000000
namespace ATG.PaperIIIHalting
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.GuardedResourcePrograms
open ATGPaperIIIV0Arith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIIActualMixedCut ATGPaperIIIInterpreterSchedule PaperI.NativeFormula
open scoped Computability
noncomputable section

def haltEval (w:Nat) : Option Nat :=
  (Encodable.decode₂ Nat.Partrec.Code w.unpair.2.unpair.1).bind
    (fun c=>Nat.Partrec.Code.evaln w.unpair.1 c w.unpair.2.unpair.2)

theorem haltEval_prim : Primrec haltEval := by
  have hd := (Primrec.decode₂ (α:=Nat.Partrec.Code)).comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  have hw : Primrec (@Prod.fst Nat Nat.Partrec.Code) := Primrec.fst
  have hc : Primrec (@Prod.snd Nat Nat.Partrec.Code) := Primrec.snd
  have hu := Primrec.unpair.comp hw
  have ht := Primrec.fst.comp hu
  have hi := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp hu))
  exact Primrec.option_bind hd (Nat.Partrec.Code.primrec_evaln.comp ((ht.pair hc).pair hi))

def haltWithin (w:Nat) : Nat := if (haltEval w).isSome then 1 else 0

theorem haltWithin_prim : Primrec haltWithin := by
  have h : PrimrecPred (fun w:Nat=>(haltEval w).isSome) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp haltEval_prim).of_eq (fun _=>by simp))
  exact Primrec.ite h (Primrec.const 1) (Primrec.const 0)

theorem haltingSet_iff_within (n:Nat) : n∈haltingSet ↔ ∃ k,haltWithin (Nat.pair k n)=1 := by
  constructor
  · rintro ⟨c,hc,hh⟩
    have hv:(c.eval n.unpair.2).get hh∈c.eval n.unpair.2 := Part.get_mem hh
    obtain ⟨k,hk⟩:=Nat.Partrec.Code.evaln_complete.mp hv
    refine ⟨k,?_⟩
    simp [haltWithin,haltEval,Nat.unpair_pair,←hc,Encodable.decode₂_encode,
      show Nat.Partrec.Code.evaln k c n.unpair.2=some ((c.eval n.unpair.2).get hh) from hk]
  · rintro ⟨k,hk⟩
    have hk' : (haltEval (Nat.pair k n)).isSome := by
      unfold haltWithin at hk
      split at hk
      · assumption
      · contradiction
    have h : ((Encodable.decode₂ Nat.Partrec.Code n.unpair.1).bind
        (fun c=>Nat.Partrec.Code.evaln k c n.unpair.2)).isSome := by
      simpa only [haltEval,Nat.unpair_pair] using hk'
    cases he:Encodable.decode₂ Nat.Partrec.Code n.unpair.1 with
    | none=>simp [he] at h
    | some c=>
      refine ⟨c,Encodable.decode₂_eq_some.mp he,?_⟩
      have hv:(Nat.Partrec.Code.evaln k c n.unpair.2).isSome:=by simpa [he] using h
      obtain ⟨v,hv'⟩:=Option.isSome_iff_exists.mp hv
      have hh : v∈c.eval n.unpair.2:=Nat.Partrec.Code.evaln_complete.mpr ⟨k,hv'⟩
      exact hh.1

def HaltBody (P:FullFormula) : FullFormula :=
  .someN (.someN (.and (PairFormula (.var 1) (.var 2) (.var 0)) (GraphApp P (.var 0) .one)))

def HaltRaw (P:FullFormula) (x:Nat) : FullFormula :=
  .someN (.and (.bounded (.eq (.var 0) (natTerm x))) (HaltBody P))

def HaltSentence (P:FullFormula) (x:Nat) : FullFormula := universalClose (HaltRaw P x)

theorem haltRaw_true {P:FullFormula} (hP:Represents haltWithin P) (x:Nat) (h:x∈haltingSet)
    (M:Model.{0,0}) (HV:Satisfies M V0.Axiom) (n:NEnv M) (s:SEnv M) :
    Holds M n s (HaltRaw P x) := by
  obtain ⟨k,hk⟩:=(haltingSet_iff_within x).mp h
  refine ⟨nv M x,?_,nv M k,nv M (Nat.pair k x),?_,?_⟩
  · change nv M x=evalTerm M _ s (natTerm x)
    exact (evalNatTerm_generic M x _ s).symm
  · exact pair_true M HV _ s _ _ _ k x rfl rfl rfl
  · apply app_true hP M HV _ s (Nat.pair k x) _ _ rfl
    rw [hk]
    change M.one=nv M 1
    exact (zero_add (basic_facts M HV s) HV s M.one).symm

theorem haltRaw_std {P:FullFormula} (hP:Represents haltWithin P) (x:Nat)
    (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    Holds stdCanonical n s (HaltRaw P x) ↔ x∈haltingSet := by
  rw [haltingSet_iff_within]
  change (∃ a:Nat, a=evalTerm stdCanonical (push a n) s (natTerm x) ∧
    ∃ k w:Nat,Holds stdCanonical (push w (push k (push a n))) s
      (PairFormula (.var 1) (.var 2) (.var 0)) ∧
        Holds stdCanonical (push w (push k (push a n))) s (GraphApp P (.var 0) .one)) ↔ _
  simp only [evalNatTerm_generic,pair_std,app_std hP,evalTerm,push]
  rw [show numValue stdCanonical x=x from nv_std x]
  change (∃ a:Nat,a=x ∧ ∃ k w:Nat,w=Nat.pair k a ∧ 1=haltWithin w) ↔ _
  constructor
  · rintro ⟨a,rfl,k,w,rfl,h⟩
    exact ⟨k,h.symm⟩
  · rintro ⟨k,hk⟩
    exact ⟨x,rfl,k,Nat.pair k x,rfl,hk.symm⟩

theorem haltSentence_provable {P:FullFormula} (hP:Represents haltWithin P) (x:Nat) (h:x∈haltingSet) :
    Provable V0.Axiom (HaltSentence P x) := by
  apply universalClose_provable
  exact (literal_complete _ _).mpr (fun M HV n s=>haltRaw_true hP x h M HV n s)

theorem haltSentence_std {P:FullFormula} (hP:Represents haltWithin P) (x:Nat)
    (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    Holds stdCanonical n s (HaltSentence P x) → x∈haltingSet :=
  fun h=>(haltRaw_std hP x n s).mp (universalClose_elim _ _ _ _ _ _ h)

theorem HaltRaw_code_prim (P:FullFormula) : Primrec (fun x:Nat=>godelFull (HaltRaw P x)) :=
  (tag1_prim 8).comp ((tag2_prim 3).comp
    ((tag1_prim 0).comp ((tag2_prim 2).comp
      (Primrec.const (godelTerm (.var 0))) (numeralCode_prim.of_eq (fun x=>numeralCode_exact x))))
    (Primrec.const (godelFull (HaltBody P))))

theorem HaltSentence_code_prim (P:FullFormula) : Primrec (fun x:Nat=>godelFull (HaltSentence P x)) := by
  apply (closeData_prim.comp (fullData_prim.comp (HaltRaw_code_prim P))).of_eq
  intro x
  simp [HaltSentence,fullData,decodeFull_godel,closeData_exact]

theorem std_twoPrime_zero (p q:Nat) (hp:0<p) (hq:0<q) (s t:ℝ) :
    Satisfies stdCanonical (twoPrimeCut p q s t 0) := by
  intro z hz
  rcases hz with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩
  · exact std_satisfies_V0 z hv
  · exact std_guardedNative a d _ (Nat.pow_pos hp)
  · exact std_guardedNative a d _ (Nat.pow_pos hq)
  · exact False.elim ((not_lt_of_ge (rate_pos ha hd).le) hr)

theorem haltSentence_D_iff {P:FullFormula} (hP:Represents haltWithin P)
    (p q:Nat) [Fact p.Prime] [Fact q.Prime] (S:Set Nat) (x:Nat) :
    cantorFiberTheory p q S (HaltSentence P x) ↔ x∈haltingSet := by
  constructor
  · intro h
    have H:=h _ (cantorFiber_endpoint_lo S)
    let u:=frontierPoint (1/4)
    have HM:Satisfies stdCanonical (closedTwoPrime p q u.1 u.2 0):=
      closedSeed_standard _ (std_twoPrime_zero p q (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos _ _)
    let s:SEnv stdCanonical:=fun _=>⟨[],by simp [ATG.CanonicalStrings.Canon]⟩
    exact haltSentence_std hP x (fun _=>stdCanonical.zero) s (theorem_sound H.2 stdCanonical HM _ _)
  · intro h u hu
    have hd:=haltSentence_provable hP x h
    refine ⟨universalClose_closed _,?_⟩
    apply (closedSeed_provable_actual _ _).mpr
    exact derives_mono (fun _ hz=>Or.inl hz) hd

theorem haltSentence_K_iff {P:FullFormula} (hP:Represents haltWithin P)
    (p:Nat) [Fact p.Prime] (S:Set Nat) (x:Nat) :
    KcantorTheory p S (HaltSentence P x) ↔ x∈haltingSet := by
  constructor
  · intro h
    have H:=h _ (cantorFiber_endpoint_lo S)
    let u:=frontierPoint (1/4)
    have HM:Satisfies stdCanonical (actualKCut p u.1 u.2):=K_standard_model p (Fact.out : p.Prime).pos _ _
    let s:SEnv stdCanonical:=fun _=>⟨[],by simp [ATG.CanonicalStrings.Canon]⟩
    exact haltSentence_std hP x (fun _=>stdCanonical.zero) s (theorem_sound H.2 stdCanonical HM _ _)
  · intro h u hu
    exact ⟨universalClose_closed _,derives_mono (fun _ hz=>Or.inl hz) (haltSentence_provable hP x h)⟩

theorem halting_D_turing_lower (p q:Nat) [Fact p.Prime] [Fact q.Prime] (S:Set Nat) :
    haltingOracle ≤ᵀ theoremOracle (cantorFiberTheory p q S) := by
  classical
  obtain ⟨P,hP⟩:=primitive_recursive_representable (Primrec.nat_iff.mp haltWithin_prim)
  have H:=primitive_oracle_comp (g:=theoremOracle (cantorFiberTheory p q S)) (HaltSentence_code_prim P)
  convert H using 1
  funext x
  unfold haltingOracle theoremOracle setOracle
  rw [actualTheoremCodes_exact,haltSentence_D_iff hP]

theorem halting_K_turing_lower (p:Nat) [Fact p.Prime] (S:Set Nat) :
    haltingOracle ≤ᵀ theoremOracle (KcantorTheory p S) := by
  classical
  obtain ⟨P,hP⟩:=primitive_recursive_representable (Primrec.nat_iff.mp haltWithin_prim)
  have H:=primitive_oracle_comp (g:=theoremOracle (KcantorTheory p S)) (HaltSentence_code_prim P)
  convert H using 1
  funext x
  unfold haltingOracle theoremOracle setOracle
  rw [actualTheoremCodes_exact,haltSentence_K_iff hP]

end
end ATG.PaperIIIHalting

#print axioms ATG.PaperIIIHalting.haltEval_prim
#print axioms ATG.PaperIIIHalting.haltWithin_prim
#print axioms ATG.PaperIIIHalting.haltingSet_iff_within
#print axioms ATG.PaperIIIHalting.haltRaw_true
#print axioms ATG.PaperIIIHalting.haltRaw_std
#print axioms ATG.PaperIIIHalting.haltSentence_provable
#print axioms ATG.PaperIIIHalting.haltSentence_std
#print axioms ATG.PaperIIIHalting.HaltRaw_code_prim
#print axioms ATG.PaperIIIHalting.HaltSentence_code_prim
#print axioms ATG.PaperIIIHalting.std_twoPrime_zero
#print axioms ATG.PaperIIIHalting.haltSentence_D_iff
#print axioms ATG.PaperIIIHalting.haltSentence_K_iff
#print axioms ATG.PaperIIIHalting.halting_D_turing_lower
#print axioms ATG.PaperIIIHalting.halting_K_turing_lower
