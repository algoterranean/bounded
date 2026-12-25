import PaperIVSeries1081Sentence

namespace ATG.PaperIVSeries1081.Literal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.PaperIHorizonCut1072 ATG.PaperIHorizonCanonical1072 ATG.StandardV0 Filter
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1078 ATG.PaperIVSeries1077
open ATG.PaperIVSeries1080 ATG.PaperIVSeries1081
open ATG.PaperIVSeries1080.Candidate ATG.PaperIVSeries1081.Candidate
open PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 3000000

def tSeq (n : Nat→Nat) : Nat→Nat := fun i=>firstPass (n i)
def bSeq (n : Nat→Nat) : Nat→Nat := fun i=>checkerBit (n i)

theorem t_retained (n : Nat→Nat) (hn : RN ultraBase n) : RN ultraBase (tSeq n) :=
  rn_mono (rn_add hn (rn_const ultraBase 2)) (Filter.Eventually.of_forall fun i=>first_pass_bound (n i))

theorem checker_bit_bound (n : Nat) : checkerBit n≤1 := by
  rw [(checker_correct n).2]
  exact mechanical_bit ultraSchedule.slope ultraSchedule.slope_pos.le
    (ultraSchedule.slope_lt_one rfl rfl).le n

theorem b_retained (n : Nat→Nat) : RN ultraBase (bSeq n) :=
  rn_mono (rn_const ultraBase 1) (Filter.Eventually.of_forall fun i=>checker_bit_bound (n i))

def Rseq (n : Nat→Nat) : Nat→List Bool := fun i=>packRef (n i) (firstPass (n i))
def Wseq (n : Nat→Nat) : Nat→List Bool :=
  fun i=>packTrace (ultraDen i) (n i) (cycleCode (ultraNum i) (ultraDen i))

def Tnum (n : Nat→Nat) (hn : RN ultraBase n) : Num ultraBase :=
  mkNum (tSeq n) (t_retained n hn)
def Bnum (n : Nat→Nat) : Num ultraBase := mkNum (bSeq n) (b_retained n)
def Rword (n : Nat→Nat) (hn : RN ultraBase n) : CWord ultraBase :=
  mkCW (Rseq n) (ref_retained n hn) (fun i=>reference_canon _ _)
def Wword (n : Nat→Nat) (hn : RN ultraBase n) : CWord ultraBase :=
  mkCW (Wseq n) (cand_retained n hn) (fun i=>chronology_canon _ _ _)

theorem ref_cut (N : Num ultraBase) :
    Eval (canonical ultraBase) (refN (M:=canonical ultraBase) N (Tnum (nr N) (nr_ret N)) (Bnum (nr N)))
      (fun _=>Rword (nr N) (nr_ret N)) referenceFormula := by
  let nf : Nat→Nat→Nat := fun j=>if j=0 then nr N else if j=1 then tSeq (nr N) else bSeq (nr N)
  have hn : ∀ j,RN ultraBase (nf j) := by
    intro j
    unfold nf
    split
    · exact nr_ret N
    · split
      · exact t_retained _ (nr_ret N)
      · exact b_retained _
  have hs := (eval_mk_coord referenceFormula nf (fun _=>Rseq (nr N)) hn
      (fun _=>ref_retained _ (nr_ret N)) (fun _ i=>reference_canon _ _)).mpr
    (Filter.Eventually.of_forall fun i=>reference_packed_complete (nr N i))
  have he : (fun j=>mkNum (nf j) (hn j)) =
      refN (M:=canonical ultraBase) N (Tnum (nr N) (nr_ret N)) (Bnum (nr N)) := by
    funext j
    by_cases h0:j=0
    · subst j
      exact mk_num_rep N
    · by_cases h1:j=1
      · subst j; rfl
      · simp only [nf,refN,h0,h1,if_false]
        rfl
  rw [he] at hs
  exact hs

/-- For every retained unary index, the actual complete candidate
chronology of the literal nonstandard cycle gives the same bit as
the retained reference. All actual bit-string witnesses are retained. -/
theorem candidate_cut (N : Num ultraBase) :
    Eval (canonical ultraBase) (candN (M:=canonical ultraBase) Q N (Bnum (nr N)))
      (candS (M:=canonical ultraBase) Ecode (Wword (nr N) (nr_ret N))) traceF := by
  let nf : Nat→Nat→Nat := fun j=>if j=0 then ultraDen else if j=1 then nr N else bSeq (nr N)
  let sf : Nat→Nat→List Bool := fun j=>if j=0 then Wseq (nr N) else fun i=>cycleCode (ultraNum i) (ultraDen i)
  have hn : ∀ j,RN ultraBase (nf j) := by
    intro j; unfold nf
    split
    · exact rn_base ultraBase
    · split
      · exact nr_ret N
      · exact b_retained _
  have hs : ∀ j,RN ultraBase (fun i=>(sf j i).length) := by
    intro j; unfold sf
    split
    · exact cand_retained _ (nr_ret N)
    · exact code_retained
  have hc : ∀ j i,Canon (sf j i) := by
    intro j i; unfold sf
    split
    · exact chronology_canon _ _ _
    · exact cycle_canon _ _
  have hall : ∀ᶠ i in (U:Filter Nat),Eval listModel (fun j=>nf j i) (fun j=>sf j i) traceF := by
    obtain ⟨k,hk⟩ := (rn_iff ultraBase _).mp (nr_ret N)
    exact (hk.and (eventually_above k)).mono fun i hi=>by
      have hnq : nr N i≤ultraDen i^k := hi.1
      have hlarge : nr N i≤2^(ultraDen i^k) :=
        le_trans hnq (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<2)))
      have hh := checker_binary_horizon i k (Nat.le_of_lt hi.2) (nr N i) hlarge
      have hcode := cycleCode_valid (ultraNum i) (ultraDen i) (ultra_den_pos i)
      have hdec := cycleCode_decode (ultraNum i) (ultraDen i) (ultra_den_pos i) (num_lt_den i).le
      have hout : stationary (leftMatrix (ultraDen i) (cycleCode (ultraNum i) (ultraDen i)))
          (bulkMatrix (ultraDen i) (cycleCode (ultraNum i) (ultraDen i)))
          (rightMatrix (ultraDen i) (cycleCode (ultraNum i) (ultraDen i))) (nr N i)=
          (checkerBit (nr N i):F₂) := by
        rw [hdec.1,hdec.2.1,hdec.2.2,rational_cycle_exact _ _ _ (ultra_den_pos i),hh]
      exact (trace_exact _ _ _ _ _).mpr
        (pack_trace_complete _ _ _ _ hcode (checker_bit_bound _) hout)
  have hr := (eval_mk_coord traceF nf sf hn hs hc).mpr hall
  have heN : (fun j=>mkNum (nf j) (hn j)) = candN (M:=canonical ultraBase) Q N (Bnum (nr N)) := by
    funext j
    by_cases h0:j=0
    · subst j;rfl
    · by_cases h1:j=1
      · subst j; exact mk_num_rep N
      · simp only [nf,candN,h0,h1,if_false];rfl
  have heS : (fun j=>mkCW (sf j) (hs j) (hc j)) = candS (M:=canonical ultraBase) Ecode (Wword (nr N) (nr_ret N)) := by
    funext j
    by_cases h0:j=0
    · subst j;rfl
    · simp only [sf,candS,h0,if_false];rfl
  rw [heN,heS] at hr
  exact hr

/-- The genuine canonical cut actually satisfies the closed literal
stationary totality sentence, not only a coordinate semantic statement. -/
theorem cut_total (N : NEnv (canonical ultraBase)) (S : SEnv (canonical ultraBase)) :
    Holds (canonical ultraBase) N S totalSentence := by
  apply (total_semantics _ _ _).mpr
  refine ⟨Q,Ecode,code_valid_cut,?_⟩
  intro n
  exact ⟨Tnum (nr n) (nr_ret n),Bnum (nr n),Rword (nr n) (nr_ret n),Wword (nr n) (nr_ret n),
    ref_cut n,candidate_cut n⟩

/-- Both sides of the literal supplied-record unary stationary
nonrepresentation sentence are unprovable in the actual TV0 proof
calculus. The standard canonical model refutes totality and the actual
canonical ultra cut satisfies it. -/
theorem literal_independence_TV0 :
    ¬Provable ATG.MonotoneTV0.TV0Axiom (.not totalSentence) ∧
    ¬Provable ATG.MonotoneTV0.TV0Axiom totalSentence := by
  constructor
  · apply countermodel_nonproof (canonical ultraBase) (canonical_TV0 ultraBase)
      (fun _=>(canonical ultraBase).zero) (fun _=>ATG.PaperIHorizonFinal1072.emptyCanonical ultraBase)
    exact fun h=>h (cut_total _ _)
  · exact countermodel_nonproof stdCanonical ATG.MonotoneTV0.std_satisfies_TV0
      (fun _=>stdCanonical.zero) (fun _=>ATG.PaperIHorizonFinal1072.stdMark [])
      (standard_not_total _ _)

theorem literal_independence_V0 :
    ¬Provable ATG.TwoSorted.V0.Axiom (.not totalSentence) ∧
    ¬Provable ATG.TwoSorted.V0.Axiom totalSentence := by
  constructor
  · apply countermodel_nonproof (canonical ultraBase) (canonical_V0 ultraBase)
      (fun _=>(canonical ultraBase).zero) (fun _=>ATG.PaperIHorizonFinal1072.emptyCanonical ultraBase)
    exact fun h=>h (cut_total _ _)
  · exact countermodel_nonproof stdCanonical ATG.StandardV0.std_satisfies_V0
      (fun _=>stdCanonical.zero) (fun _=>ATG.PaperIHorizonFinal1072.stdMark [])
      (standard_not_total _ _)

end
end ATG.PaperIVSeries1081.Literal
