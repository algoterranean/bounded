import PaperIIPCMParamBody
import PaperIIPCMParamGrowSegment
/-! Actual complete repeated table body/growth trajectory in one cyclic
native search table, from initial packed empty unary Ready. Every source
call is an actual native run at its original fixed-degree bound, and the
same large physical horizon supports all calls. The real external input
head determines the loop count. -/
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMParamLoop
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
open PCMTablesLoopFull (Search body grow spec)

theorem bodyCyclic (P:Search) (M:Bool) (pre tail:List Phase) (X V Y:Word)
    (T h L l n:Nat) (A B:List Nat) (prior:Word)
    (hh:h≤X.length+1) (hi:V.length+1≤L) (hn:n≤L) (gB:Good B)
    (ready:Ready A 0 L V)
    (hs:(srun P V L n).state=P.q)
    (hy:(srun P V L n).output=Y) :
    ∃ t C,t≤n*(40*L+152)+36*L+8*Y.length+117 ∧
      run (spec P M pre tail) X (cfg2 M T (offset pre) h 0 l A B prior) t=
      cfg2 M T (branch pre (body P M)) h 0 l C B (prior++PCMTablesEncoding.frame Y) ∧
      Ready C 0 L V ∧ Y.length≤L := by
  let b:=body P M
  let g:=grow M
  let post:List Phase:=fork::(g++[fork]++tail)
  obtain ⟨t,C,ht,hr,hready,hY⟩:=PCMParamBody.bodySegment pre post P M X V Y T h L l n A B prior hh hi hn gB ready hs hy
  have he:pre++PCMTablesBodyFull.phases P M++post=full pre b g tail:=by
    simp [full,post,b,body,List.append_assoc]
  rw [he] at hr
  have hh':branch pre b≤again pre b g:=Nat.le_of_lt (PCMTablesCyclicLink.branch_again pre b g)
  have hrun:=transfer_endpoint pre b g tail M X T (offset pre) h 0 l t (branch pre b) h 0 l
    A B C B prior (prior++PCMTablesEncoding.frame Y) ready.work0.good gB
    (Or.inr (by omega)) (Or.inr hh') hr
  exact ⟨t,C,ht,hrun,hready,hY⟩

theorem growCyclic (P:Search) (M:Bool) (pre tail:List Phase) (X V:Word)
    (T h L l:Nat) (A B:List Nat) (prior:Word)
    (hh:h≤X.length+1) (hi:V.length+1≤L) (gB:Good B)
    (ready:Ready A 0 L V) :
    let C:=A.set (PCMVirtualSector.cell (PCMFiveSector.offset 0 L 2) (V.length+1)) 2
    ∃ t≤8*L+4*V.length+35,
      run (spec P M pre tail) X (cfg2 M T (branch pre (body P M)+1) h 0 l A B prior) t=
      cfg2 M T (again pre (body P M) (grow M)) h 0 l C B prior ∧
      Ready C 0 L (V++[true]) := by
  intro C
  let b:=body P M
  let g:=grow M
  let before:=pre++b++[fork]
  obtain ⟨t,ht,hr,hready⟩:=PCMParamGrowSegment.growSegment before (fork::tail) M X V T h L l A B prior hh hi gB ready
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

theorem loop (P:Search) (M:Bool) (pre tail:List Phase) (X V:Word) (N:Nat) (hXN:V.length+N=X.length)
    (T L l:Nat) (A B:List Nat) (prior:Word) (f:Word→Word)
    (hL:X.length+1≤L) (gB:Good B) (ready:Ready A 0 L V)
    (source:∀ i≤N,∃ n≤L,(srun P (V++unary i) L n).state=P.q ∧
      (srun P (V++unary i) L n).output=f (V++unary i)) :
    ∃ t C,t≤(N+1)*(40*L*L+250*L+180) ∧
      run (spec P M pre tail) X (cfg2 M T (offset pre) (V.length+1) 0 l A B prior) t=
      cfg2 M T (tailStart pre (body P M) (grow M)) (X.length+1) 0 l C B
        (outputAt (fun u=>f (V++u)) prior (N+1)) ∧ Ready C 0 L (V++unary N) := by
  let G:=step .search (some (code (spec P M pre tail))) X
  let c0:=cfg2 M T (offset pre) (V.length+1) 0 l A B prior
  let U:=40*L*L+250*L+180
  let g:=fun u=>f (V++u)
  have aux:∀ j≤N,∃ t C,t≤j*U ∧ iter G c0 t=
      cfg2 M T (offset pre) (V.length+j+1) 0 l C B (outputAt g prior j) ∧ Ready C 0 L (V++unary j):=by
    intro j hj
    induction j with
    | zero=>exact ⟨0,A,by simp [U],by simp [iter,c0,outputAt,PCMTablesEncoding.frames],by simpa [unary] using ready⟩
    | succ j ih=>
      obtain ⟨t,C,ht,hr,hR⟩:=ih (by omega)
      obtain ⟨n,hn,hs,ho⟩:=source j (by omega)
      obtain ⟨u,D',hu,hU,hRD,hY⟩:=bodyCyclic P M pre tail X (V++unary j) (f (V++unary j)) T (V.length+j+1) L l n
        C B (outputAt g prior j) (by omega) (by simp [unary];omega) hn gB hR hs ho
      have hOut:=output_succ g prior j
      change outputAt g prior (j+1)=outputAt g prior j++PCMTablesEncoding.frame (f (V++unary j)) at hOut
      rw [←hOut] at hU
      have hFork:=fork_more pre (body P M) (grow M) tail M X T (V.length+j) 0 l D' B (outputAt g prior (j+1))
        (by omega) hRD.work0.good gB
      obtain ⟨v,hv,hV,hNext⟩:=growCyclic P M pre tail X (V++unary j) T (V.length+j+2) L l D' B (outputAt g prior (j+1)) (by omega) (by simp [unary];omega) gB hRD
      let E:=D'.set (PCMVirtualSector.cell (PCMFiveSector.offset 0 L 2) ((V++unary j).length+1)) 2
      have hJump:=jump pre (body P M) (grow M) tail M X T (V.length+j+2) 0 l E B (outputAt g prior (j+1))
        (by omega) hNext.work0.good gB
      change iter G _ u=_ at hU
      change iter G _ v=_ at hV
      change G _=_ at hFork hJump
      have hmul:=Nat.mul_le_mul_right (40*L+152) hn
      have he:L*(40*L+152)=40*L*L+152*L:=by rw [Nat.mul_add,Nat.mul_comm L (40*L),Nat.mul_comm L 152]
      rw [he] at hmul
      have hVL:(V++unary j).length=V.length+j:=by simp [unary]
      have hRNext:Ready E 0 L (V++unary (j+1)):=by simpa [E,unary,List.replicate_add,List.append_assoc] using hNext
      refine ⟨t+u+1+v+1,E,?_,?_,hRNext⟩
      · rw [Nat.succ_mul]
        dsimp [U] at ht ⊢
        omega
      · rw [iter,iter_add,iter,iter_add,hr,hU,hFork,hV,hJump]
        all_goals (congr 1 <;> omega)
  obtain ⟨t,C,ht,hr,hR⟩:=aux N (by omega)
  obtain ⟨n,hn,hs,ho⟩:=source N (by omega)
  obtain ⟨u,D',hu,hU,hRD,hY⟩:=bodyCyclic P M pre tail X (V++unary N) (f (V++unary N)) T (X.length+1) L l n
    C B (outputAt g prior N) (by omega) (by simp [unary];omega) hn gB hR hs ho
  have hOut:=output_succ g prior N
  change outputAt g prior (N+1)=outputAt g prior N++PCMTablesEncoding.frame (f (V++unary N)) at hOut
  rw [←hOut] at hU
  have hFork:=fork_last pre (body P M) (grow M) tail M X T 0 l D' B (outputAt g prior (N+1)) hRD.work0.good gB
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
    have hPos:V.length+N+1=X.length+1:=by omega
    rw [hPos] at hr
    rw [iter,iter_add,hr,hU,hFork]
#print axioms bodyCyclic
#print axioms growCyclic
#print axioms loop
end ATG.PaperII.PCMParamLoop
