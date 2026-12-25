import PaperIIPCMTablesBodyFull
import PaperIIPCMNormalizeSearch
/-! Actual complete repeated table body/growth trajectory in one cyclic
native search table, from initial packed empty unary Ready. Every source
call is an actual native run at its original fixed-degree bound, and the
same large physical horizon supports all calls. The real external input
head determines the loop count. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMTablesLoopFull
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good)
open PCMNativePhaseList (Phase offset)
open PCMSearchPhase (cfg2 run)
open PCMCutoff (iter iter_add)
open PCMTablesCyclicLink (full branch again fork tailStart)
open PCMTablesCyclicTransfer (transfer_endpoint)
open PCMTablesCycleCount (outputAt output_succ fork_more fork_last jump)
open PCMTablesUnaryGrow (unary)
open SourceVirtualReady (Ready)
open PCMSearchBuffer (srun)
abbrev Search:=PCMSearchTwin.Spec

def body (P:Search) (M:Bool):List Phase:=PCMTablesBodyFull.phases P M
def grow (M:Bool):List Phase:=PCMTablesGrowFull.phases M
def spec (P:Search) (M:Bool) (pre tail:List Phase):PCMSearchTwin.Spec:=
  PCMTablesCyclicLink.spec pre (body P M) (grow M) tail

theorem bodyCyclic (P:Search) (M:Bool) (pre tail:List Phase) (X Y:Word)
    (T h L l i n:Nat) (A B:List Nat) (prior:Word)
    (hh:h≤X.length+1) (hi:i+1≤L) (hn:n≤L) (gB:Good B)
    (ready:Ready A 0 L (unary i))
    (hs:(srun P (unary i) L n).state=P.q)
    (hy:(srun P (unary i) L n).output=Y) :
    ∃ t C,t≤n*(40*L+152)+36*L+8*Y.length+117 ∧
      run (spec P M pre tail) X (cfg2 M T (offset pre) h 0 l A B prior) t=
      cfg2 M T (branch pre (body P M)) h 0 l C B (prior++PCMTablesEncoding.frame Y) ∧
      Ready C 0 L (unary i) ∧ Y.length≤L := by
  let b:=body P M
  let g:=grow M
  let post:List Phase:=fork::(g++[fork]++tail)
  obtain ⟨t,C,ht,hr,hready,hY⟩:=PCMTablesBodyFull.bodySegment pre post P M X Y T h L l i n A B prior hh hi hn gB ready hs hy
  have he:pre++PCMTablesBodyFull.phases P M++post=full pre b g tail:=by
    simp [full,post,b,body,List.append_assoc]
  rw [he] at hr
  have hh':branch pre b≤again pre b g:=Nat.le_of_lt (PCMTablesCyclicLink.branch_again pre b g)
  have hrun:=transfer_endpoint pre b g tail M X T (offset pre) h 0 l t (branch pre b) h 0 l
    A B C B prior (prior++PCMTablesEncoding.frame Y) ready.work0.good gB
    (Or.inr (by omega)) (Or.inr hh') hr
  exact ⟨t,C,ht,hrun,hready,hY⟩

theorem growCyclic (P:Search) (M:Bool) (pre tail:List Phase) (X:Word)
    (T h L l i:Nat) (A B:List Nat) (prior:Word)
    (hh:h≤X.length+1) (hi:i+1≤L) (gB:Good B)
    (ready:Ready A 0 L (unary i)) :
    let C:=A.set (PCMVirtualSector.cell (PCMFiveSector.offset 0 L 2) (i+1)) 2
    ∃ t≤8*L+4*i+35,
      run (spec P M pre tail) X (cfg2 M T (branch pre (body P M)+1) h 0 l A B prior) t=
      cfg2 M T (again pre (body P M) (grow M)) h 0 l C B prior ∧
      Ready C 0 L (unary (i+1)) := by
  intro C
  let b:=body P M
  let g:=grow M
  let before:=pre++b++[fork]
  obtain ⟨t,ht,hr,hready⟩:=PCMTablesGrowFull.growSegment before (fork::tail) M X T h L l i A B prior hh hi gB ready
  have he:before++PCMTablesGrowFull.phases M++fork::tail=full pre b g tail:=by
    simp [before,full,g,grow,List.append_assoc]
  rw [he] at hr
  have hOff:offset before=branch pre b+1:=by
    unfold before branch
    rw [PCMNativePhaseList.offset_append]
    rfl
  rw [hOff] at hr
  have hend:offset (before++PCMTablesGrowFull.phases M)=again pre b g:=rfl
  rw [hend] at hr
  have hrun:=transfer_endpoint pre b g tail M X T (branch pre b+1) h 0 l t (again pre b g) h 0 l
    A B C B prior prior ready.work0.good gB (Or.inl (by omega)) (Or.inr (by omega)) hr
  exact ⟨t,ht,hrun,hready⟩

theorem sourceLength (P:Search) (X:Word) (L n:Nat) (hn:n≤L) :
    (srun P X L n).output.length≤L:=by
  obtain ⟨s,h,k,l,A,B,o,he,_,hlen,_,_⟩:=PCMSearchBuffer.exact_buffer P X L n hn
  rw [he]
  exact hlen.trans hn

/-- The complete genuine cyclic loop, requiring only a real terminal source
history for each unary input. This premise will be discharged by its
ordinary normalized TotalRaw routine at one common horizon. -/
theorem loop (P:Search) (M:Bool) (pre tail:List Phase) (X:Word)
    (T L l:Nat) (A B:List Nat) (prior:Word) (f:Word→Word)
    (hL:X.length+1≤L) (gB:Good B) (ready:Ready A 0 L (unary 0))
    (source:∀ i≤X.length,∃ n≤L,(srun P (unary i) L n).state=P.q ∧
      (srun P (unary i) L n).output=f (unary i)) :
    ∃ t C,t≤(X.length+1)*(40*L*L+250*L+180) ∧
      run (spec P M pre tail) X (cfg2 M T (offset pre) 1 0 l A B prior) t=
      cfg2 M T (tailStart pre (body P M) (grow M)) (X.length+1) 0 l C B
        (outputAt f prior (X.length+1)) ∧ Ready C 0 L (unary X.length) := by
  let G:=step .search (some (code (spec P M pre tail))) X
  let c0:=cfg2 M T (offset pre) 1 0 l A B prior
  let U:=40*L*L+250*L+180
  have aux:∀ j≤X.length,∃ t C,t≤j*U ∧ iter G c0 t=
      cfg2 M T (offset pre) (j+1) 0 l C B (outputAt f prior j) ∧ Ready C 0 L (unary j):=by
    intro j hj
    induction j with
    | zero=>exact ⟨0,A,by simp [U],by simp [iter,c0,outputAt,PCMTablesEncoding.frames],ready⟩
    | succ j ih=>
      obtain ⟨t,C,ht,hr,hR⟩:=ih (by omega)
      obtain ⟨n,hn,hs,ho⟩:=source j (by omega)
      obtain ⟨u,D',hu,hU,hRD,hY⟩:=bodyCyclic P M pre tail X (f (unary j)) T (j+1) L l j n
        C B (outputAt f prior j) (by omega) (by omega) hn gB hR hs ho
      have hOut:=output_succ f prior j
      change outputAt f prior (j+1)=outputAt f prior j++PCMTablesEncoding.frame (f (unary j)) at hOut
      rw [←hOut] at hU
      have hFork:=fork_more pre (body P M) (grow M) tail M X T j 0 l D' B (outputAt f prior (j+1))
        (by omega) hRD.work0.good gB
      obtain ⟨v,hv,hV,hNext⟩:=growCyclic P M pre tail X T (j+2) L l j D' B (outputAt f prior (j+1)) (by omega) (by omega) gB hRD
      let E:=D'.set (PCMVirtualSector.cell (PCMFiveSector.offset 0 L 2) (j+1)) 2
      have hJump:=jump pre (body P M) (grow M) tail M X T (j+2) 0 l E B (outputAt f prior (j+1))
        (by omega) hNext.work0.good gB
      change iter G _ u=_ at hU
      change iter G _ v=_ at hV
      change G _=_ at hFork hJump
      have hmul:=Nat.mul_le_mul_right (40*L+152) hn
      have he:L*(40*L+152)=40*L*L+152*L:=by rw [Nat.mul_add,Nat.mul_comm L (40*L),Nat.mul_comm L 152]
      rw [he] at hmul
      refine ⟨t+u+1+v+1,E,?_,?_,hNext⟩
      · rw [Nat.succ_mul]
        dsimp [U] at ht ⊢
        omega
      · rw [iter,iter_add,iter,iter_add,hr,hU,hFork,hV,hJump]
  obtain ⟨t,C,ht,hr,hR⟩:=aux X.length (by omega)
  obtain ⟨n,hn,hs,ho⟩:=source X.length (by omega)
  obtain ⟨u,D',hu,hU,hRD,hY⟩:=bodyCyclic P M pre tail X (f (unary X.length)) T (X.length+1) L l X.length n
    C B (outputAt f prior X.length) (by omega) (by omega) hn gB hR hs ho
  have hOut:=output_succ f prior X.length
  change outputAt f prior (X.length+1)=outputAt f prior X.length++PCMTablesEncoding.frame (f (unary X.length)) at hOut
  rw [←hOut] at hU
  have hFork:=fork_last pre (body P M) (grow M) tail M X T 0 l D' B (outputAt f prior (X.length+1)) hRD.work0.good gB
  change iter G _ u=_ at hU
  change G _=_ at hFork
  have hmul:=Nat.mul_le_mul_right (40*L+152) hn
  have he:L*(40*L+152)=40*L*L+152*L:=by rw [Nat.mul_add,Nat.mul_comm L (40*L),Nat.mul_comm L 152]
  rw [he] at hmul
  refine ⟨t+u+1,D',?_,?_,hRD⟩
  · rw [Nat.succ_mul]
    dsimp [U] at ht
    omega
  · change iter G c0 _=_
    rw [iter,iter_add,hr,hU,hFork]
#print axioms bodyCyclic
#print axioms growCyclic
#print axioms sourceLength
#print axioms loop
end ATG.PaperII.PCMTablesLoopFull
