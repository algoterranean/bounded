import PaperIIPCMTotalSerial
import PaperIIPCMSearchDecode
import PaperIIPCMWordCompFull
import PaperIIProducerBasic

/-! Normalize each actual legal polynomial-time source routine without
discarding the append-only output on rejection. The redirected table
agrees on every live action except the terminal-state label. -/
namespace ATG.PaperII.SourceRoutineTotal
open PaperI.Native PCMSearchTwin PCMSearchPhase PCMNormalizeSearch
open PCMClockSplice (Good read_good)
open PCMCutoff (iter)
open PCMKernelClosure
abbrev Spec:=PCMSearchTwin.Spec

def redirect (P : Spec) : Spec where
  q:=P.q
  action:=fun s a w v=>{P.action s a w v with dest := min (P.action s a w v).dest P.q}
  pos:=P.pos
  legal:=by
    intro s a w v hs ha hw hv
    obtain ⟨hd,h1,h2,h3,h4,h5,h6⟩:=P.legal s a w v hs ha hw hv
    exact ⟨(Nat.min_le_right _ _).trans (by omega),h1,h2,h3,h4,h5,h6⟩

def clamp (P : Spec) (c : Config) : Config :=
  {c with state := min c.state P.q}

theorem clamp_live (P : Spec) (c : Config) (h:c.state<P.q) :
    clamp P c=c := by
  cases c
  simp [clamp,Nat.min_eq_left (Nat.le_of_lt h)]

theorem redirect_step (P : Spec) (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hs:s<P.q) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .search (some (code (redirect P))) F (cfg T s h k l A B out)=
      clamp P (step .search (some (code P)) F (cfg T s h k l A B out)) := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ (show s<(redirect P).q from hs) hw hv,
      step_live _ _ _ _ _ _ _ _ _ _ hs hw hv]
  rfl

theorem mirror (P : Spec) (F : Word) (T s h k l : Nat) (A B : List Nat) (out : Word)
    (hs:s≤P.q) (hA:Good A) (hB:Good B) (n : Nat)
    (pre:∀ j<n,(run P F (cfg T s h k l A B out) j).state<P.q) :
    run (redirect P) F (cfg T s h k l A B out) n =
      clamp P (run P F (cfg T s h k l A B out) n) := by
  induction n with
  | zero => simp [run,iter,clamp,cfg,Nat.min_eq_left hs]
  | succ n ih =>
    have hn:=ih (fun j hj=>pre j (by omega))
    change step .search (some (code (redirect P))) F (run (redirect P) F (cfg T s h k l A B out) n)=
      clamp P (step .search (some (code P)) F (run P F (cfg T s h k l A B out) n))
    rw [hn,clamp_live _ _ (pre n (by omega))]
    obtain ⟨v,x,k',l',A',B',out',he,hA',hB'⟩:=PCMSearchPhase.shape P F T s h k l A B out n hA hB
    have hl:=pre n (by omega)
    rw [he] at hl
    rw [he]
    exact redirect_step P F T v x k' l' A' B' out' hl (read_good _ _ hA') (read_good _ _ hB')

theorem base_mirror (P : Spec) (F : Word) (T n : Nat)
    (pre:∀ j<n,(baseRun P F T j).state<P.q) :
    baseRun (redirect P) F T n=clamp P (baseRun P F T n) := by
  unfold baseRun at *
  apply mirror P F T 0 0 0 0 _ _ [] (Nat.zero_le _)
  · exact PCMClockSplice.zero_good T
  · exact PCMClockSplice.zero_good T
  · exact pre

theorem source_budget_bound (R : SourceModel.Routine) (F : Word) :
    SourceModel.budget R F ≤ (F.length+2)^(R.degree+R.coeff+1) := by
  let b:=F.length+2
  have hb:2≤b:=by dsimp [b];omega
  have hc:R.coeff≤b^R.coeff:=(ProducerBasic.le_pow R.coeff).trans (Nat.pow_le_pow_left hb _)
  change R.coeff*b^R.degree≤b^(R.degree+R.coeff+1)
  calc
    R.coeff*b^R.degree ≤ b^R.coeff*b^R.degree := Nat.mul_le_mul_right _ hc
    _ = b^(R.coeff+R.degree) := (Nat.pow_add ..).symm
    _ ≤ b^(R.degree+R.coeff+1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem source_total (R : SourceModel.Routine) :
    TotalRaw (SourceModel.value R) := by
  let P:=PCMSearchDecode.decode R.code R.legal
  let d:=R.degree+R.coeff+1
  refine ⟨redirect P,d,by dsimp [d];omega,?_⟩
  intro F T hT
  let n:=SourceModel.firstTime R F
  have hn:n≤(F.length+2)^d:=(SourceModel.firstTime_spec R F).1.trans (source_budget_bound R F)
  have hnt:n≤T:=hn.trans hT
  have hcode:code P=R.code:=PCMSearchDecode.code_exact R.code R.legal
  have hbase:∀j,baseRun P F T j=SourceModel.sourceAt R F T j:=by
    intro j
    rw [PCMTotalSerial.base_eq,hcode]
    rfl
  have hq:P.q=R.code.q:=rfl
  have hpre:∀ j<n,(baseRun P F T j).state<P.q:=by
    intro j hj
    rw [hbase,hq]
    exact SourceModel.actual_live R F T hnt j hj
  have he:=base_mirror P F T n hpre
  have hs:P.q≤(baseRun P F T n).state:=by
    rw [hbase,hq]
    exact SourceModel.actual_stop R F T hnt
  refine ⟨n,hn,?_,?_⟩
  · rw [he]
    change min (baseRun P F T n).state P.q=P.q
    exact Nat.min_eq_right hs
  · rw [he]
    change (baseRun P F T n).output=SourceModel.value R F
    rw [hbase]
    exact SourceModel.actual_value R F T hnt

theorem raw_comp (f g : Word→Word) (hf:TotalRaw f) (hg:TotalRaw g) :
    TotalRaw (fun F=>g (f F)) := by
  have hmark:=PCMWordCompFull.totalComp f g hf hg
  simpa using PCMPairTransforms.transform (fun F=>g (f F)) false hmark

#print axioms clamp_live
#print axioms redirect_step
#print axioms mirror
#print axioms base_mirror
#print axioms source_budget_bound
#print axioms source_total
#print axioms raw_comp
end ATG.PaperII.SourceRoutineTotal
