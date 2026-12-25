import PNP.Intuitionistic.ParsedWriterInput

/-! Every well-formed raw bounded-acceptance instance is now transformed into
the exact frozen SAT word by one fixed polynomial-time machine, with a clean
output tape. The malformed-input branch still needs its accepting fallback. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedSATWriter

open PNP.Strings PNP.TM PNP.Complexity Tape

def machine := seq ParsedWriterInput.rawMachine CleanSystemWriter.machine
def writerSize : Polynomial := Polynomial.compose ParsedWriterInput.sizePolynomial ParsedStepSource.outputPolynomial
def polynomial : Polynomial := Polynomial.add ParsedWriterInput.rawPolynomial
  (Polynomial.compose CleanSystemWriter.polynomial writerSize)

theorem polynomial_eval (size : Nat) : polynomial.eval size=ParsedWriterInput.rawPolynomial.eval size+
    CleanSystemWriter.polynomial.eval (writerSize.eval size) := by
  rw [polynomial,Polynomial.eval_add,Polynomial.eval_compose]

theorem parsed_run (raw input : BitString) (clock : Nat) (M : EffNTM n)
    (hp : UniversalBoundedNP.instanceCode.parse raw=some ((⟨n,M⟩,input,clock),[])) :
    ∃ k, k≤polynomial.eval raw.length ∧ ∃ actual,
      steps machine (initConfig machine raw) k=⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (initTape (BoundedSAT.word M input clock)) := by
  obtain ⟨a,ha,first,ht,he,hs⟩ := ParsedWriterInput.raw_parsed_run raw input clock M hp
  have hsize : SystemWriter.sourceLength (BoundedSAT.system M input clock)+BoundedSAT.variableBound n input clock+2≤writerSize.eval raw.length := by
    simpa only [writerSize,Polynomial.eval_compose] using hs
  obtain ⟨b,hb,out,hu,he'⟩ := CleanSystemWriter.run_blank_tail (BoundedSAT.system M input clock) []
    (BoundedSAT.variableBound n input clock) (writerSize.eval raw.length) []
    (by simp only [List.length_nil]; omega)
  simp only [List.append_nil,List.nil_append] at hu he'
  obtain ⟨actual,hv,he''⟩ := run_of_tapeEquiv CleanSystemWriter.machine he hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs ParsedWriterInput.rawMachine CleanSystemWriter.machine _ _ _ a b .accept ht hv
  exact ⟨k,by rw [polynomial_eval]; omega,actual,hr,he''.trans he'⟩

theorem reject_run (raw : BitString) (hp : InstanceSyntax.parse raw=none) :
    ∃ k, k≤polynomial.eval raw.length ∧
      steps machine (initConfig machine raw) k=
        ⟨.halted .reject,InstanceSyntax.resultTape raw (InputStateBound.sourceFrame raw)⟩ := by
  obtain ⟨a,ha,ht⟩ := ParsedWriterInput.raw_reject_run raw hp
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject ParsedWriterInput.rawMachine CleanSystemWriter.machine _ _ a ht
  exact ⟨k,by rw [polynomial_eval]; omega,hr⟩

theorem polynomial_time : polyTime machine := by
  refine ⟨polynomial,?_⟩
  intro raw
  have hrun : ∃ k, k≤polynomial.eval raw.length ∧ (steps machine (initConfig machine raw) k).IsHalted := by
    cases hp : InstanceSyntax.parse raw with
    | none =>
        obtain ⟨k,hk,ht⟩ := reject_run raw hp
        exact ⟨k,hk,by rw [ht]; exact ⟨_,rfl⟩⟩
    | some value =>
        obtain ⟨⟨n,M⟩,input,clock⟩ := value
        obtain ⟨k,hk,_,ht,_⟩ := parsed_run raw input clock M
          ((InstanceSyntax.parse_spec raw (⟨n,M⟩,input,clock)).mp hp)
        exact ⟨k,hk,by rw [ht]; exact ⟨_,rfl⟩⟩
  obtain ⟨k,hk,hh⟩ := hrun
  change (steps machine (initConfig machine raw) (polynomial.eval raw.length)).IsHalted
  rw [show polynomial.eval raw.length=k+(polynomial.eval raw.length-k) by omega,steps_add,steps_of_halted hh]
  exact hh

theorem computes_on_parsed (raw : BitString) (hp : (InstanceSyntax.parse raw).isSome=true) :
    ∃ k, k≤polynomial.eval raw.length ∧ ∃ actual,
      steps machine (initConfig machine raw) k=⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (initTape (BoundedSAT.reduce raw)) := by
  cases he : InstanceSyntax.parse raw with
  | none => simp [he] at hp
  | some value =>
      obtain ⟨⟨n,M⟩,input,clock⟩ := value
      have hparse := (InstanceSyntax.parse_spec raw (⟨n,M⟩,input,clock)).mp he
      simpa only [BoundedSAT.reduce,hparse] using parsed_run raw input clock M hparse

end PNP.Intuitionistic.SATArithmetic.ParsedSATWriter
