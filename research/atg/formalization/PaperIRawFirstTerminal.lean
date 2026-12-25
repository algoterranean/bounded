import PaperIIPCMCutoff
import PaperIILoader
import PaperIIFairProducer
namespace PaperI.RawSearchDecisionCompiler
open ATG.PaperII PaperI.Native
open scoped Classical
noncomputable section
set_option maxHeartbeats 200000
theorem iter_to_fair (f : Config→Config) (c : Config) (n : Nat) :
    PCMCutoff.iter f c n=ATG.PaperII.FairProducer.iterate f c n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [PCMCutoff.iter,ATG.PaperII.FairProducer.iterate,ih]

/-- From any actual finite terminal row reached under a physical tape
horizon, extract the genuine first-terminal trace at its own minimal
horizon. Exact initial row and first positive time are checked. -/
theorem extractFirst (C : Code) (E F : Bits) (T t : Nat) (v : Bool)
    (hp:parseMarked .decision E=some C) (ht:t≤T)
    (hterm:(PCMCutoff.iter (step .decision (some C) F) (initial .decision (some C) T) t).state=
      (if v then C.q else C.q+1)) :
    ∃ j cs,j≤t ∧ firstTerminalRows .decision C F j cs ∧
      (cs.getD j (initial .decision (some C) j)).state=(if v then C.q else C.q+1) := by
  classical
  let run:=step .decision (some C) F
  let c:=initial .decision (some C) T
  have hqt : C.q≤(PCMCutoff.iter run c t).state := by
    change _≤(PCMCutoff.iter (step .decision (some C) F) (initial .decision (some C) T) t).state
    rw [hterm];cases v <;> simp
  have hex:∃ u,C.q≤(PCMCutoff.iter run c u).state:=⟨t,hqt⟩
  let j:=Nat.find hex
  have hj:j≤t:=Nat.find_min' hex hqt
  have hjterm:C.q≤(PCMCutoff.iter run c j).state:=Nat.find_spec hex
  have hjlive (n : Nat) (hn:n<j):(PCMCutoff.iter run c n).state<C.q:=
    Nat.lt_of_not_ge (Nat.find_min hex hn)
  have hjpos:0<j:=by
    by_contra hn
    have he:j=0:=by omega
    have hz:=hjterm
    rw [he,PCMCutoff.iter] at hz
    change C.q≤(initial .decision (some C) T).state at hz
    rw [ legal_initial_live hp] at hz
    have hq:0<C.q:=(parseMarked_exact hp).choose_spec.2.1
    omega
  have hfreeze:∀ u,PCMCutoff.iter run (PCMCutoff.iter run c j) u=PCMCutoff.iter run c j := by
    intro u
    induction u with
    | zero=>rfl
    | succ u ih=>
      rw [PCMCutoff.iter,ih]
      exact terminal_frozen (k:=.decision) (C:=C) (F:=F) (c:=PCMCutoff.iter run c j) hjterm
  have hlast : (PCMCutoff.iter run c j).state=(if v then C.q else C.q+1) := by
    have he:PCMCutoff.iter run c t=PCMCutoff.iter run c j := by
      rw [show t=j+(t-j) by omega,PCMCutoff.iter_add,hfreeze]
    rw [←he];exact hterm
  let cs:=makeChain run (initial .decision (some C) j) j
  have hpad (n : Nat) (hn:n≤j) :
      (PCMCutoff.iter run (initial .decision (some C) j) n).state=(PCMCutoff.iter run c n).state := by
    have hlegal : ATG.PaperII.Loader.Legal .decision C:=by
      obtain ⟨body,he,hq,hl,hr,ha⟩:=parseMarked_exact hp
      exact ⟨hq,(parseMarked_rows hp).1,ha⟩
    have hpj:=ATG.PaperII.FairProducer.pad_iterate .decision C F j (T-j) n (ATG.PaperII.Loader.serialize_exact _ _ hlegal) hn
    rw [show j+(T-j)=T by omega] at hpj
    rw [iter_to_fair,iter_to_fair]
    exact (congrArg Config.state hpj).symm
  have hrows : RowsSem .decision (some C) F j cs :=
    (checkRows_exact _ _ _ _ _).mp ((checkRows_exact _ _ _ _ _).mpr
      ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩)
  have hrow (n : Nat) (hn:n≤j) : (cs.getD n (initial .decision (some C) j)).state=
      (PCMCutoff.iter run c n).state := by
    unfold cs
    rw [ATG.PaperII.Loader.makeChain_getD_at _ _ _ _ _ hn,←PCMCutoff.iter_chain,hpad n hn]
  have hfinal : (cs.getD j (initial .decision (some C) j)).state=(if v then C.q else C.q+1):=(hrow j le_rfl).trans hlast
  refine ⟨j,cs,hj,⟨hrows,hjpos,?_,?_⟩,hfinal⟩
  · intro n hn
    rw [hrow n hn.le];exact hjlive n hn
  · rw [hfinal];cases v <;> simp

#print axioms iter_to_fair
#print axioms extractFirst
end
end PaperI.RawSearchDecisionCompiler
