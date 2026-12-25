import PaperIIPCMRunSearchFull

/-! Normalize any represented native source to a genuinely terminal
two-work native routine emitting exactly its raw old source result.
The runSearch wrapper was proved to append a final true marker, even
on failure. All transitions entering its global accepted terminal
emit precisely that marker. Suppress ONLY that final actual append.
This is distinct from dropping the source's own final output bit. -/
namespace ATG.PaperII.PCMNormalizeSearch
open PaperI.Native PCMSearchTwin PCMClocked PCMKernelClosure
open PCMClockSplice (Good zeroTape zero_good read_good)
open PCMCutoff (iter iter_add)
open PCMSearchPhase (run shape)

def suppressAction (P : PCMSearchTwin.Spec) (s a w v : Nat) : Action :=
  let r:=P.action s a w v
  if r.dest=P.q then {r with out:=0} else r

def suppress (P : PCMSearchTwin.Spec) : PCMSearchTwin.Spec where
  q:=P.q
  action:=suppressAction P
  pos:=P.pos
  legal:=by
    intro s a w v hs ha hw hv
    obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=P.legal s a w v hs ha hw hv
    unfold suppressAction
    dsimp
    split <;> simp [hd,hi,h1,h2,h3,h4,ho]

def acceptMarker (P : PCMSearchTwin.Spec) : Prop :=
  ∀ s a w v,s<P.q→a<4→w<3→v<3→(P.action s a w v).dest=P.q→(P.action s a w v).out=2

theorem wrapperMarker (P : PCMDecisionTwin.Spec) (M : Bool) :
    acceptMarker (PCMSearchWrapper.spec P M) := by
  intro s a w v hs ha hw hv hd
  change s<PCMSearchWrapper.q P at hs
  change (PCMSearchWrapper.action P M s a w v).dest=PCMSearchWrapper.q P at hd
  change (PCMSearchWrapper.action P M s a w v).out=2
  by_cases h:s<P.q
  · have hd':(P.action s a w v).dest=PCMSearchWrapper.q P:=by simpa [PCMSearchWrapper.action,h] using hd
    have hD: (P.action s a w v).dest≤P.q+1:=(P.legal _ _ _ _ h ha hw hv).1
    unfold PCMSearchWrapper.q at hd';omega
  · by_cases h0:s=P.q
    · have hd':PCMSearchWrapper.skip1 P=PCMSearchWrapper.q P:=by simpa [PCMSearchWrapper.action,h,h0] using hd
      unfold PCMSearchWrapper.skip1 PCMSearchWrapper.q at hd';omega
    · by_cases h2:s=P.q+1
      · simp [PCMSearchWrapper.action,h2]
      · by_cases h3:s<PCMSearchWrapper.skip2 P
        · have hl:s-PCMSearchWrapper.skip1 P<PCMOutputSkip.spec.q:=by
            change s-PCMSearchWrapper.skip1 P<4
            unfold PCMSearchWrapper.skip1 PCMSearchWrapper.skip2 at *;omega
          have hd':(PCMSearchWrapper.phase M PCMOutputSkip.spec (PCMSearchWrapper.skip1 P) (s-PCMSearchWrapper.skip1 P) a w v).dest=
            PCMSearchWrapper.q P:=by simpa [PCMSearchWrapper.action,h,h0,h2,h3] using hd
          have hb:=PCMSearchWrapper.phase_legal M PCMOutputSkip.spec (PCMSearchWrapper.skip1 P) (PCMSearchWrapper.skip1 P+PCMOutputSkip.spec.q)
            (s-PCMSearchWrapper.skip1 P) a w v (by omega) hl ha hw hv
          have hD:=hb.1
          rw [hd'] at hD
          change PCMSearchWrapper.q P≤PCMSearchWrapper.skip1 P+4+1 at hD
          unfold PCMSearchWrapper.q PCMSearchWrapper.skip1 at hD;omega
        · by_cases h4:s<PCMSearchWrapper.advanceO P
          · have hl:s-PCMSearchWrapper.skip2 P<PCMOutputSkip.spec.q:=by
              change s-PCMSearchWrapper.skip2 P<4
              unfold PCMSearchWrapper.skip2 PCMSearchWrapper.advanceO at *;omega
            have hd':(PCMSearchWrapper.phase M PCMOutputSkip.spec (PCMSearchWrapper.skip2 P) (s-PCMSearchWrapper.skip2 P) a w v).dest=
              PCMSearchWrapper.q P:=by simpa [PCMSearchWrapper.action,h,h0,h2,h3,h4] using hd
            have hb:=PCMSearchWrapper.phase_legal M PCMOutputSkip.spec (PCMSearchWrapper.skip2 P) (PCMSearchWrapper.skip2 P+PCMOutputSkip.spec.q)
              (s-PCMSearchWrapper.skip2 P) a w v (by omega) hl ha hw hv
            have hD:=hb.1
            rw [hd'] at hD
            change PCMSearchWrapper.q P≤PCMSearchWrapper.skip2 P+4+1 at hD
            unfold PCMSearchWrapper.q PCMSearchWrapper.skip2 at hD;omega
          · by_cases h5:s<PCMSearchWrapper.drainO P
            · have hd':s+1=PCMSearchWrapper.q P:=by
                cases M <;> simpa [PCMSearchWrapper.action,h,h0,h2,h3,h4,h5] using hd
              unfold PCMSearchWrapper.q PCMSearchWrapper.drainO at *;omega
            · have hl:s-PCMSearchWrapper.drainO P<2:=by
                unfold PCMSearchWrapper.q PCMSearchWrapper.drainO at *;omega
              let p:=s-PCMSearchWrapper.drainO P
              have hcases:p=0 ∨ p=1:=by omega
              have hD:(PCMSearchWrapper.phase M PCMOutputDrain.spec (PCMSearchWrapper.drainO P) p a w v).dest=
                PCMSearchWrapper.q P:=by simpa [PCMSearchWrapper.action,h,h0,h2,h3,h4,h5,p] using hd
              have hgoal:(PCMSearchWrapper.phase M PCMOutputDrain.spec (PCMSearchWrapper.drainO P) p a w v).out=2 := by
                cases M <;> rcases hcases with hc|hc
                all_goals rw [hc] at hD ⊢
                all_goals simp [PCMSearchWrapper.phase,PCMSearchPhase.embed,PCMOutputDrain.spec,PCMOutputDrain.action,
                  PCMSearchWrapper.q,PCMSearchWrapper.drainO] at hD ⊢
                all_goals split <;> simp_all
              simpa [PCMSearchWrapper.action,h,h0,h2,h3,h4,h5,p] using hgoal

def baseRun (P : PCMSearchTwin.Spec) (F : Word) (T n : Nat) : Config :=
  run P F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) n

theorem stepSame (P : PCMSearchTwin.Spec) (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hs:s<P.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3)
    (hn:(step .search (some (code P)) F (cfg T s h k l A B out)).state≠P.q) :
    step .search (some (code (suppress P))) F (cfg T s h k l A B out)=
      step .search (some (code P)) F (cfg T s h k l A B out) := by
  let a:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  have hd:a.dest≠P.q:=by rw [step_live _ _ _ _ _ _ _ _ _ _ hs hw hv] at hn;exact hn
  rw [step_live (suppress P) _ _ _ _ _ _ _ _ _ hs hw hv,step_live P _ _ _ _ _ _ _ _ _ hs hw hv]
  change (let r:=if a.dest=P.q then {a with out:=0} else a;cfg T r.dest
    (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
    (A.set k r.write) (B.set l r.write2) (out++appendAction .search r.out))=_
  rw [if_neg hd]

theorem finalSuppress (P : PCMSearchTwin.Spec) (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (HM:acceptMarker P) (hs:s<P.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3)
    (ht:(step .search (some (code P)) F (cfg T s h k l A B out)).state=P.q) :
    let z:=step .search (some (code (suppress P))) F (cfg T s h k l A B out)
    z.state=P.q ∧ z.output=out ∧
      (step .search (some (code P)) F (cfg T s h k l A B out)).output=mark out := by
  let a:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  have hd:a.dest=P.q:=by rw [step_live _ _ _ _ _ _ _ _ _ _ hs hw hv] at ht;exact ht
  have ho:a.out=2:=HM s _ _ _ hs (inputSymbol_bound _ _) hw hv hd
  intro z
  have hz:z=cfg T a.dest (moveInput F.length h a.inputMove) (moveHead k a.workMove) (moveHead l a.workMove2)
    (A.set k a.write) (B.set l a.write2) out:=by
    unfold z
    rw [step_live (suppress P) _ _ _ _ _ _ _ _ _ hs hw hv]
    change (let r:=if a.dest=P.q then {a with out:=0} else a;cfg T r.dest
      (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
      (A.set k r.write) (B.set l r.write2) (out++appendAction .search r.out))=_
    simp [hd,appendAction]
  refine ⟨by rw [hz];exact hd,by rw [hz];rfl,?_⟩
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs hw hv]
  change out++appendAction .search a.out=mark out
  rw [ho]
  rfl

theorem suppressTerminal (P : PCMSearchTwin.Spec) (F : Word) (T n : Nat) (w : Word)
    (HM:acceptMarker P) (hs:(baseRun P F T n).state=P.q) (ho:(baseRun P F T n).output=mark w) :
    ∃ t≤n,(baseRun (suppress P) F T t).state=P.q ∧ (baseRun (suppress P) F T t).output=w := by
  let E:=fun i=>P.q≤(baseRun P F T i).state
  have hE:∃ i,E i:=⟨n,by dsimp [E];rw [hs]⟩
  let j:=Nat.find hE
  have hj:j≤n:=Nat.find_min' hE (by dsimp [E];rw [hs])
  have hJ:E j:=Nat.find_spec hE
  have pre:∀ i<j,(baseRun P F T i).state<P.q:=by
    intro i hi
    have hn:=Nat.find_min hE hi
    dsimp [E] at hn;omega
  have he:baseRun P F T n=baseRun P F T j:=by
    unfold baseRun run
    rw [show n=j+(n-j) by omega,iter_add]
    change iter (step .search (some (code P)) F) (baseRun P F T j) (n-j)=_
    generalize n-j=k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hJ
  have hj0:j≠0:=by
    intro h0
    have hp:=hJ
    rw [h0] at hp
    change P.q≤0 at hp
    have:=P.pos;omega
  let m:=j-1
  have hm:j=m+1:=by omega
  have hmirror:∀ i≤m,baseRun (suppress P) F T i=baseRun P F T i:=by
    intro i hi
    induction i with
    | zero=>rfl
    | succ i ih=>
      have hi':i≤m:=by omega
      have hLive:=pre i (by omega)
      have hNext:=pre (i+1) (by omega)
      obtain ⟨s,h,k,l,A,B,out,hcfg,gA,gB⟩:=shape P F T 0 0 0 0 (zeroTape T) (zeroTape T) [] i (zero_good _) (zero_good _)
      change baseRun P F T i=_ at hcfg
      rw [hcfg] at hLive
      change s<P.q at hLive
      change (step .search (some (code P)) F (baseRun P F T i)).state<P.q at hNext
      rw [hcfg] at hNext
      change step .search (some (code (suppress P))) F (baseRun (suppress P) F T i)=
        step .search (some (code P)) F (baseRun P F T i)
      rw [ih hi',hcfg]
      exact stepSame _ _ _ _ _ _ _ _ _ _ hLive (read_good _ _ gA) (read_good _ _ gB) (by omega)
  obtain ⟨s,h,k,l,A,B,out,hcfg,gA,gB⟩:=shape P F T 0 0 0 0 (zeroTape T) (zeroTape T) [] m (zero_good _) (zero_good _)
  change baseRun P F T m=_ at hcfg
  have hLive:=pre m (by omega)
  rw [hcfg] at hLive
  change s<P.q at hLive
  rw [he,hm] at hs ho
  change (step .search (some (code P)) F (baseRun P F T m)).state=P.q at hs
  change (step .search (some (code P)) F (baseRun P F T m)).output=mark w at ho
  rw [hcfg] at hs ho
  obtain ⟨hz,hout,hold⟩:=finalSuppress P F T s h k l A B out HM hLive (read_good _ _ gA) (read_good _ _ gB) hs
  have hEq:out=w:=by
    have h:=hold.symm.trans ho
    exact List.append_cancel_right h
  refine ⟨j,hj,?_,?_⟩
  · rw [hm]
    change (step .search (some (code (suppress P))) F (baseRun (suppress P) F T m)).state=P.q
    rw [hmirror m (by omega),hcfg];exact hz
  · rw [hm]
    change (step .search (some (code (suppress P))) F (baseRun (suppress P) F T m)).output=w
    rw [hmirror m (by omega),hcfg,hout,hEq]

/-- True native output available at a definite terminal by a fixed
polynomial number of steps, uniformly for every larger physical tape
horizon. The clock witness is not an extra input or a source oracle. -/
def TotalRaw (f : Word→Word) : Prop :=
  ∃ (P : PCMSearchTwin.Spec) (d : Nat),0<d ∧
    ∀ F T,(F.length+2)^d≤T→
      ∃ t≤(F.length+2)^d,(baseRun P F T t).state=P.q ∧ (baseRun P F T t).output=f F

theorem normalize_source (P : PCMSearchTwin.Spec) (e : Nat) :
    TotalRaw (fun F=>searchValue (PCMSearchTwin.routine P e) (mark F)) := by
  let d:=e+1
  let Q:=PCMTwoClockWrapper.spec (PCMSearchBuffer.spec P) d
  let M:=PCMTwoClockWrapper.swap d
  let R:=PCMSearchWrapper.spec Q M
  refine ⟨suppress R,2*d+14,by omega,?_⟩
  intro F T hT
  let b:=F.length+2
  let L:=b^d
  have hb:2≤b:=by dsimp [b];omega
  obtain ⟨hcap,hbound⟩:=PCMRunSearchFull.cap_bound b d hb
  change PCMFiveSector.offset 0 L 5≤b^(2*d+14) at hcap
  obtain ⟨n,z,hn,hr,hs,ho⟩:=PCMRunSearchFull.full_run P d F T (hcap.trans hT)
  change n≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+6*L+15 at hn
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+6*L+15≤b^(2*d+14) at hbound
  have hrun:baseRun R F T n=z:=hr
  have ht:(baseRun R F T n).state=R.q:=by rw [hrun];exact hs
  have hO:(baseRun R F T n).output=mark (searchValue (PCMSearchTwin.routine P e) (mark F)):=by
    rw [hrun,PCMRunSearchFull.source_value];exact ho
  obtain ⟨t,htn,hstate,hout⟩:=suppressTerminal R F T n _ (wrapperMarker Q M) ht hO
  exact ⟨t,htn.trans (hn.trans hbound),hstate,hout⟩

def noOutput : PCMSearchTwin.Spec where
  q:=1
  action:=fun _ _ w v=>⟨1,1,w,1,v,1,0⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;simp [hw,hv]

theorem noOutput_total : TotalRaw (fun _=>[]) := by
  refine ⟨noOutput,1,by decide,?_⟩
  intro F T hT
  have hstep:baseRun noOutput F T 1=cfg T 1 0 0 0 (zeroTape T) (zeroTape T) []:=by
    unfold baseRun run;rw [iter,iter,step_live _ _ _ _ _ _ _ _ _ _ (by decide) (by simp [zeroTape]) (by simp [zeroTape])]
    simp [noOutput,moveInput,moveHead,appendAction]
  refine ⟨1,by simp,?_,?_⟩
  · rw [hstep];rfl
  · rw [hstep];rfl

theorem normalize_routine (r : PCMEnum.Routine) : TotalRaw (searchRaw r) := by
  cases he:parseMarked .search r.code with
  | none =>
    have h:(searchRaw r)=(fun _=>[] ):=by funext F;simp [searchRaw,searchValue,actualLast,he]
    rw [h];exact noOutput_total
  | some C =>
    have h:searchRaw r=(fun F=>searchValue (routine (PCMSearchDecode.decode C (PCMSearchDecode.parsed_legal he)) r.degreeWord.length) (mark F)):=by
      funext F;exact (PCMSearchDecode.decode_value he F).symm
    rw [h]
    exact normalize_source _ _

/-- Every WRep can be represented by a real native program with a
uniform first-terminal bound and its exact (single) marked result,
even when the composition allocates a much larger physical horizon. -/
theorem normalize_WRep {f : Word→Word} (hf:WRep f) : TotalRaw (fun F=>mark (f F)) := by
  obtain ⟨r,hr⟩:=hf
  have h:searchRaw r=(fun F=>mark (f F)):=by funext F;exact hr F
  rw [←h];exact normalize_routine r

#print axioms normalize_source
#print axioms normalize_routine
#print axioms normalize_WRep
#print axioms wrapperMarker
#print axioms finalSuppress
#print axioms suppressTerminal
end ATG.PaperII.PCMNormalizeSearch
