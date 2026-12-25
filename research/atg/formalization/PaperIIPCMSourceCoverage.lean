import PaperIIPCMSourceNormalization
import PaperIIProducerBasic

/-! Converse representation: every actual SourceModel routine can be
turned into a fixed-clock PCM descriptor by appending the real marker,
accepting regardless of its original terminal polarity, and absorbing its
fixed coefficient in the ordinary exponent. No choice of a total program
or test of termination is used by the descriptor map. -/
namespace ATG.PaperII.PCMSourceCoverage
open PaperI.Native PCMKernelClosure PCMClocked PCMEnum PCMNormalizeSearch
open SourceModel SourceMarkerClosure SourceOutputRoutine PCMTotalSerial
set_option maxHeartbeats 1000000

def sourceDegree (P:SourceModel.Routine):Nat:=P.degree+P.coeff+1

theorem room_bound (P:SourceModel.Routine)(F:Word):
    firstTime P F+1≤(F.length+2)^(sourceDegree P):=by
  let b:=F.length+2
  have hb:2≤b:=by dsimp [b];omega
  have hq:P.coeff+1≤b^(P.coeff+1):=
    (ProducerBasic.le_pow (P.coeff+1)).trans (Nat.pow_le_pow_left hb _)
  have hroom:=room P F
  change firstTime P F+1≤(P.coeff+1)*b^P.degree at hroom
  have hmul:(P.coeff+1)*b^P.degree≤b^(sourceDegree P):=by
    rw [sourceDegree,show P.degree+P.coeff+1=(P.coeff+1)+P.degree by omega,Nat.pow_add]
    exact Nat.mul_le_mul_right _ hq
  exact hroom.trans hmul

def sourceSpec (P:SourceModel.Routine):PCMSearchTwin.Spec:=
  PCMSearchDecode.decode (markRoutine P).code (markRoutine P).legal

theorem sourceSpec_run (P:SourceModel.Routine)(F:Word)(T:Nat)
    (hT:(F.length+2)^(sourceDegree P)≤T):
    ∃ t≤(F.length+2)^(sourceDegree P),
      (baseRun (sourceSpec P) F T t).state=(sourceSpec P).q ∧
      (baseRun (sourceSpec P) F T t).output=mark (value P F):=by
  have ht:=room_bound P F
  have hroom:firstTime P F≤T:=by omega
  have hf:=flush_at markFilter P F T hroom
  dsimp only at hf
  refine ⟨firstTime P F+1,ht,?_⟩
  rw [base_eq,show PCMSearchTwin.code (sourceSpec P)=(markRoutine P).code from PCMSearchDecode.code_exact _ _]
  change _=(markRoutine P).code.q ∧ _=mark (value P F)
  rw [←mark_finish]
  exact hf

def clockedOf (P:SourceModel.Routine):PCMEnum.Routine:=
  PCMSearchTwin.routine (sourceSpec P) (sourceDegree P-1)

theorem clockedOf_value (P:SourceModel.Routine)(F:Word):
    searchRaw (clockedOf P) F=mark (value P F):=by
  let d:=sourceDegree P
  have hd:0<d:=by dsimp [d,sourceDegree];omega
  let Q:=sourceSpec P
  let T:=(F.length+2)^d
  obtain ⟨t,ht,hs,ho⟩:=sourceSpec_run P F T (Nat.le_refl _)
  have ht':t≤T:=ht
  have hfr:=base_frozen Q F T t (T-t) (by change Q.q≤(baseRun Q F T t).state;rw [hs])
  rw [show t+(T-t)=T by omega] at hfr
  have hq:(baseRun Q F T T).state=Q.q:=by rw [hfr,hs]
  have hO:(baseRun Q F T T).output=mark (value P F):=by rw [hfr,ho]
  have hlast:actualLast .search (PCMSearchTwin.routine Q (d-1)).code (mark F)
      (PCMSearchTwin.routine Q (d-1)).degree=some (PCMSearchTwin.code Q,baseRun Q F T T):=by
    have hparse:=ATG.PaperII.Loader.serialize_exact .search (PCMSearchTwin.code Q) (PCMSearchTwin.code_legal Q)
    simp only [PCMSearchTwin.routine,PCMEnum.Routine.degree,List.length_replicate,actualLast,hparse,unmark_mark,Bind.bind,Option.bind]
    rw [show d-1+1=d by omega,base_eq,←iter_eq,PCMCutoff.iter_chain]
  change searchValue (PCMSearchTwin.routine Q (d-1)) (mark F)=_
  rw [searchValue,hlast]
  change (if (baseRun Q F T T).state==Q.q then (baseRun Q F T T).output else [])=_
  rw [hq]
  simpa using hO

def clockedIndex (P:SourceModel.Routine):Nat:=wordCode (encodeRoutine (clockedOf P))

theorem clockedIndex_value (P:SourceModel.Routine)(F:Word):
    searchRaw (routineAt (clockedIndex P)) F=mark (value P F):=by
  rw [clockedIndex,routineAt_surjective,clockedOf_value]

theorem sourceCovers : Covers PCMSourceNormalization.sourceAt :=by
  intro P
  refine ⟨clockedIndex P,fun F=>?_⟩
  rw [PCMSourceNormalization.sourceAt,PCMSourceNormalization.rawSource_value,clockedIndex_value]
  simp [mark]

theorem clockedIndex_H (P:SourceModel.Routine)(m:Nat):
    PCMClockedChecker.H (clockedIndex P) m=mark (value P (List.replicate m true)) :=
  clockedIndex_value _ _

#print axioms room_bound
#print axioms sourceSpec_run
#print axioms clockedOf
#print axioms clockedOf_value
#print axioms clockedIndex_value
#print axioms sourceCovers
#print axioms clockedIndex_H
end ATG.PaperII.PCMSourceCoverage
