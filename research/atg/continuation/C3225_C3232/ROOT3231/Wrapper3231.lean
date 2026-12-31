import OrdinaryBuilder2990
import PNP.TM.PrependBits

namespace ROOT3231
open A2966 A2982 A2990 PNP.TM
open ATG.PaperII (Word)
open ATG.PaperII.Loader ATG.PaperII.CanonicalRecords
open PaperI.Native

/-- Exactly the ordinary physical checker with its witness predicate
    parameterized; the chronological tape and clock are unchanged. -/
def GenCheck (V : Word → Word → Bool) (E Fm u w : Word) (c : OrdinaryCert) : Bool :=
  match parse E, unmark Fm with
  | some ⟨_,M⟩, some F =>
    decide (c.elapsed > 0 ∧ c.degree > 0 ∧ u = degreeWord c.degree) &&
    checkHistory M F c.elapsed c.yes c.rows &&
    checkPackedClock (F.length+2) c.elapsed c.degree c.clock &&
    (if c.yes then V Fm c.assignment else !V Fm w)
  | _, _ => false

theorem original_is_generic (E F u w : Word) (c : OrdinaryCert) :
    GenCheck ATG.PaperII.RawParser.verify E F u w c =
      checkOrdinaryQ E F u w c := by
  rfl

/-- Actual state-chain compiler prefix to fixed interpreter.
    Its selected input is the original raw x, not the target horizon. -/
def wrapped (header : Word) (I : TM n) : TM (PrependBits.states header + n) :=
    PNP.TM.seq (PrependBits.machine header) I

theorem wrapped_states (header : Word) (I : TM n) :
    PrependBits.states header + n = 2*header.length+1+n := by
  rw [PrependBits.states_eq]

theorem wrapped_halt (header x : Word) (I : TM n) (t : Nat) (sign : HaltState)
    (h : (steps I (initConfig I (header ++ x)) t).state = .halted sign) :
    ∃ k, k ≤ 2*header.length+1+t ∧
      (steps (wrapped header I) (initConfig (wrapped header I) x) k).state = .halted sign := by
  obtain ⟨j,hj,mid,hmid,he⟩ := PrependBits.run header x
  let out := (steps I (initConfig I (header ++ x)) t).tape
  have hfull : steps I (initConfig I (header ++ x)) t = ⟨.halted sign,out⟩ := by
    cases hst : steps I (initConfig I (header ++ x)) t
    simp_all [out]
  obtain ⟨actual,hactual,_⟩ := run_of_tapeEquiv I he hfull
  obtain ⟨k,hk,hs⟩ := seq_bounded_runs (PrependBits.machine header) I
      (initTape x) mid actual j t sign hmid hactual
  exact ⟨k,by omega,congrArg PNP.TM.Config.state hs⟩

/-- Direct finite table composition with a clean reduction transducer:
    no universal interpreter or degree-dependent startup. -/
theorem clean_precompose_halt (P : TM n) (M : TM m)
    (x y : Word) (p t : Nat) (sign : HaltState)
    (hp : CleanOutputsWithin P x y p)
    (ht : (steps M (initConfig M y) t).state = .halted sign) :
    ∃ k, k ≤ p+t ∧
      (steps (PNP.TM.seq P M) (initConfig (PNP.TM.seq P M) x) k).state = .halted sign := by
  obtain ⟨j,hj,mid,hmid,he⟩ := hp
  let out := (steps M (initConfig M y) t).tape
  have hfull : steps M (initConfig M y) t = ⟨.halted sign,out⟩ := by
    cases hst : steps M (initConfig M y) t
    simp_all [out]
  obtain ⟨actual,hactual,_⟩ := run_of_tapeEquiv M he hfull
  obtain ⟨k,hk,hs⟩ := seq_bounded_runs P M (initTape x) mid actual j t sign hmid hactual
  exact ⟨k,by omega,congrArg PNP.TM.Config.state hs⟩

/-- Full ordinary certificate, not a padded run. Parameterized
    independently of SAT/CP semantics. -/
theorem build_generic_exact (V : Word → Word → Bool) (M : TM n)
    (F w a : Word) (B k d : Nat) (yes : Bool)
    (h : (steps M (initConfig M F) k).state = .halted (if yes then .accept else .reject))
    (hk : k≤B) (hd : 0<d) (hcap : k≤(F.length+2)^d)
    (hv : (if yes then V (mark F) a else !V (mark F) w)=true) :
    let c := buildOrdinary M F a B d yes
    0<c.elapsed ∧ c.elapsed≤k ∧ c.degree=d ∧ c.yes=yes ∧
      GenCheck V (serialize M) (mark F) (degreeWord d) w c=true := by
  obtain ⟨t,ht,htk,hs⟩ := actual_first_exists M F k yes h
  have hf := firstWithin_exact M _ t B yes hs (by omega)
  have hclock := clockWord_valid (F.length+2) t d (by omega) (by omega) (htk.trans hcap)
  have hhist := (checkHistory_exact M F t yes (traceRows M (initConfig M F) t)).mpr ⟨rfl,hs⟩
  dsimp [buildOrdinary]
  rw [hf]
  simp only [Option.getD_some]
  refine ⟨ht,htk,trivial,trivial,?_⟩
  simp [GenCheck,serialize_parse,unmark_mark,ht,hd,hhist,hclock,hv]

#print axioms original_is_generic
#print axioms wrapped_states
#print axioms wrapped_halt
#print axioms clean_precompose_halt
#print axioms build_generic_exact
end ROOT3231
