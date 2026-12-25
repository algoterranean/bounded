import PaperIIPCMPairTransforms
import PaperIISourceSerialPlus

/-! Interoperability with the independently verified native source
serial/reset compiler. TotalRaw programs are genuine native source
Routines with stopping bound one times b^d. Exact append closure
returns a new genuinely terminal two-work source at fixed polynomial
time, at every larger physical horizon. No assumption of generic FP
closure is used. -/
namespace ATG.PaperII.PCMTotalSerial
open PaperI.Native PCMKernelClosure PCMClocked
open PCMNormalizeSearch (TotalRaw baseRun)
open PCMClockSplice (zeroTape)
open PCMCutoff (iter iter_add iter_chain)
open FairProducer (iterate)
abbrev Spec:=PCMSearchTwin.Spec

theorem iter_eq (f : Config→Config) (c : Config) (n : Nat) : iter f c n=iterate f c n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iter,FairProducer.iterate,ih]

theorem base_eq (P : Spec) (F : Word) (T n : Nat) :
    baseRun P F T n=iterate (step .search (some (PCMSearchTwin.code P)) F)
      (initial .search (some (PCMSearchTwin.code P)) T) n := by
  rw [PCMSearchTwin.initial_cfg]
  unfold baseRun PCMSearchPhase.run
  exact iter_eq _ _ _

theorem base_frozen (P : Spec) (F : Word) (T t n : Nat)
    (h:P.q≤(baseRun P F T t).state) : baseRun P F T (t+n)=baseRun P F T t := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [show t+(n+1)=t+n+1 by omega]
    change step .search (some (PCMSearchTwin.code P)) F (baseRun P F T (t+n))=_
    rw [ih]
    exact terminal_frozen h

def ofSpec (P : Spec) (d : Nat) (f : Word→Word)
    (h:∀ F T,(F.length+2)^d≤T→ ∃ t≤(F.length+2)^d,(baseRun P F T t).state=P.q ∧ (baseRun P F T t).output=f F) :
    SourceModel.Routine where
  code:=PCMSearchTwin.code P
  legal:=PCMSearchTwin.code_legal P
  coeff:=1
  degree:=d
  stops:=by
    intro F
    simp only [Nat.one_mul]
    let T:=(F.length+2)^d
    have ht:T≤T:=Nat.le_refl _
    obtain ⟨t,ht',hs,ho⟩:=h F T ht
    change t≤T at ht'
    have hfr:=base_frozen P F T t (T-t) (by rw [hs])
    rw [show t+(T-t)=T by omega,base_eq,base_eq] at hfr
    change (PCMSearchTwin.code P).q≤(iterate (step .search (some (PCMSearchTwin.code P)) F)
      (initial .search (some (PCMSearchTwin.code P)) T) T).state
    rw [hfr,←base_eq,hs]
    exact Nat.le_refl _

theorem ofSpec_value (P : Spec) (d : Nat) (f : Word→Word)
    (h:∀ F T,(F.length+2)^d≤T→ ∃ t≤(F.length+2)^d,(baseRun P F T t).state=P.q ∧ (baseRun P F T t).output=f F) (F : Word) :
    SourceModel.value (ofSpec P d f h) F=f F := by
  let R:=ofSpec P d f h
  let T:=(F.length+2)^d
  obtain ⟨t,ht,hs,ho⟩:=h F T (Nat.le_refl _)
  have hT:t≤T:=ht
  have hR:SourceModel.firstTime R F≤t:=by
    by_contra hn
    have hl:=SourceModel.actual_live R F T (by
      have hh:SourceModel.firstTime R F≤SourceModel.budget R F:=(SourceModel.firstTime_spec R F).1
      simpa [R,ofSpec,SourceModel.budget,T] using hh) t (by omega)
    change (iterate (step .search (some (PCMSearchTwin.code P)) F) (initial .search (some (PCMSearchTwin.code P)) T) t).state<P.q at hl
    rw [←base_eq,hs] at hl
    omega
  have hstate:P.q≤(baseRun P F T (SourceModel.firstTime R F)).state:=by
    have hh:=SourceModel.actual_stop R F T (hR.trans hT)
    change P.q≤(iterate (step .search (some (PCMSearchTwin.code P)) F) (initial .search (some (PCMSearchTwin.code P)) T)
      (SourceModel.firstTime R F)).state at hh
    rwa [←base_eq] at hh
  have hfr:=base_frozen P F T (SourceModel.firstTime R F) (t-SourceModel.firstTime R F) hstate
  rw [show SourceModel.firstTime R F+(t-SourceModel.firstTime R F)=t by omega] at hfr
  have hv:SourceModel.value R F=(baseRun P F T (SourceModel.firstTime R F)).output:=by
    have hh:=SourceModel.actual_value R F T (hR.trans hT)
    change (iterate (step .search (some (PCMSearchTwin.code P)) F) (initial .search (some (PCMSearchTwin.code P)) T)
      (SourceModel.firstTime R F)).output=SourceModel.value R F at hh
    rw [←base_eq] at hh
    exact hh.symm
  rw [hv,←hfr,ho]

theorem append (f g : Word→Word) (hf:TotalRaw f) (hg:TotalRaw g) :
    TotalRaw (fun F=>f F++g F) := by
  obtain ⟨P,d,hd,hP⟩:=hf
  obtain ⟨Q,e,he,hQ⟩:=hg
  let S:=ofSpec P d f hP
  let R:=ofSpec Q e g hQ
  let C:=SourceSerialPhase.serial S R
  let E:=max d e+7
  refine ⟨C,E,by dsimp [E];omega,?_⟩
  intro F T hT
  let b:=F.length+2
  let L:=b^(max d e+1)
  have hb:2≤b:=by dsimp [b];omega
  have hc:SourceSerialPlus.cap S R F=52*L:=by
    unfold SourceSerialPlus.cap SourceSerialPlus.serialCoeff SourceSerialPlus.serialDegree
    rfl
  have hT0:52*L≤b^E:=by
    have hpow:b^E=L*b^6:=by dsimp [E,L];rw [show max d e+7=(max d e+1)+6 by omega,Nat.pow_add]
    have h52:52≤b^6:=(show 52≤2^6 by decide).trans (Nat.pow_le_pow_left hb 6)
    rw [hpow,Nat.mul_comm 52]
    exact Nat.mul_le_mul_left _ h52
  obtain ⟨hbnd,hp,hq⟩:=SourceSerialPlus.cap_room S R F
  have hcap:SourceSerialPlus.cap S R F≤T:=by rw [hc];exact hT0.trans hT
  obtain ⟨n,hn,hs,ho⟩:=SourceSerialRun.serial_run S R F T (hp.trans hcap) (hq.trans hcap)
  refine ⟨n,?_,?_,?_⟩
  · exact hn.trans (hbnd.trans (by rw [hc];exact hT0))
  · rw [base_eq];exact hs
  · rw [base_eq];change (iterate (step .search (some (PCMSearchTwin.code C)) F)
      (initial .search (some (PCMSearchTwin.code C)) T) n).output=f F++g F
    exact ho.trans (by rw [ofSpec_value,ofSpec_value])

theorem to_WRep (f : Word→Word) (hf:TotalRaw (fun F=>mark (f F))) : WRep f := by
  obtain ⟨P,d,hd,hP⟩:=hf
  refine ⟨PCMSearchTwin.routine P (d-1),fun F=>?_⟩
  let T:=(F.length+2)^d
  obtain ⟨t,ht,hs,ho⟩:=hP F T (Nat.le_refl _)
  have ht':t≤T:=ht
  have hfr:=base_frozen P F T t (T-t) (by rw [hs])
  rw [show t+(T-t)=T by omega] at hfr
  have hq:(baseRun P F T T).state=P.q:=by rw [hfr,hs]
  have hO:(baseRun P F T T).output=mark (f F):=by rw [hfr,ho]
  have hlast:actualLast .search (PCMSearchTwin.routine P (d-1)).code (mark F)
      (PCMSearchTwin.routine P (d-1)).degree=some (PCMSearchTwin.code P,baseRun P F T T):=by
    have hparse:=ATG.PaperII.Loader.serialize_exact .search (PCMSearchTwin.code P) (PCMSearchTwin.code_legal P)
    simp only [PCMSearchTwin.routine,PCMEnum.Routine.degree,List.length_replicate,actualLast,hparse,unmark_mark,Bind.bind,Option.bind]
    rw [show d-1+1=d by omega,base_eq,←iter_eq,iter_chain]
  rw [searchValue,hlast]
  change (if (baseRun P F T T).state==P.q then (baseRun P F T T).output else [])=mark (f F)
  rw [hq]
  simpa using hO

#print axioms ofSpec_value
#print axioms append
#print axioms to_WRep
end ATG.PaperII.PCMTotalSerial
