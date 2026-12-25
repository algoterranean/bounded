import PaperIIPCMRawFrameTally
set_option maxHeartbeats 400000
namespace ATG.PaperII.PCMRawFrameCleanupRewind
open PaperI.Native PCMDecisionFull
open PCMRawFrameTally (tally tallyAt tally_good)
open PCMClockSplice (Good read_good)
open KeyMove (tab_get)
open PCMCutoff (iter iter_shift)

/-- Genuine simultaneous leftward head reset. Tally origin is the sole
stop test, independent of arbitrary zero holes on the first four tapes. -/
def spec:Spec where
  q:=1
  action:=fun _ _ a b c d e=>
    let m:=if e=1 then 1 else 0
    ⟨if e=1 then 1 else 0,1,a,m,b,m,c,m,d,m,e,m⟩
  pos:=by decide
  legal:=by
    intro s u a b c d e hs hu ha hb hc hd he
    by_cases h:e=1 <;> simp [h,ha,hb,hc,hd,he]

def rewCfg (T N s k l m n i:Nat)(A B C D:List Nat):Config:=
  cfg s 0 k l m n i A B C D (tally T N)

theorem rewind (F:Word)(T N k l m n i:Nat)(A B C D:List Nat)
    (gA:Good A)(gB:Good B)(gC:Good C)(gD:Good D)
    (hk:k ≤ i)(hl:l ≤ i)(hm:m ≤ i)(hn:n ≤ i)(hi:i ≤ T):
    iter (step .decision (some (code spec)) F) (rewCfg T N 0 k l m n i A B C D) (i+1)=
      rewCfg T N spec.q 0 0 0 0 0 A B C D:=by
  induction i generalizing k l m n with
  | zero=>
    have h0:k=0:=by omega
    have h1:l=0:=by omega
    have h2:m=0:=by omega
    have h3:n=0:=by omega
    subst k;subst l;subst m;subst n
    simp only [iter]
    unfold rewCfg
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ gA) (read_good _ _ gB) (read_good _ _ gC) (read_good _ _ gD) (read_good _ _ (tally_good _ _))]
    have he:(tally T N).getD 0 0=1:=by rw [tally,tab_get _ _ _ (by omega)];simp [tallyAt]
    simp only [List.getD_eq_getElem?_getD] at he
    have hset:(tally T N).set 0 1=tally T N:=by simpa only [List.getD_eq_getElem?_getD,he] using PCMRight.set_same (tally T N) 0
    simp [spec,he,moveInput,moveHead,hset]
  | succ i ih=>
    have hs:step .decision (some (code spec)) F (rewCfg T N 0 k l m n (i+1) A B C D)=
        rewCfg T N 0 (k-1) (l-1) (m-1) (n-1) i A B C D:=by
      unfold rewCfg
      rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ gA) (read_good _ _ gB) (read_good _ _ gC) (read_good _ _ gD) (read_good _ _ (tally_good _ _))]
      have he:(tally T N).getD (i+1) 0≠1:=by rw [tally,tab_get _ _ _ (by omega)];unfold tallyAt; simp;split<;>decide
      simp only [List.getD_eq_getElem?_getD] at he
      simp [spec,he,moveInput,moveHead]
    rw [iter_shift,hs]
    exact ih _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

#print axioms rewind
end ATG.PaperII.PCMRawFrameCleanupRewind
