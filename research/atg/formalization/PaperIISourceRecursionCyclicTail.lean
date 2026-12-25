import PaperIISourceRecursionCyclicRun
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
namespace ATG.PaperII.SourceRecursionCyclic
open PaperI.Native PCMSearchTwin PCMKernelClosure
open PCMNativePhaseList (Phase)
open PCMClockSplice (Good)
open PCMCutoff (iter iter_add)
open SourceRecursionPhysical (Ready)

/-- The exact unary header, and only that header, controls the number
of body iterations. Both the N=0 case and odd/even terminal orientations
are covered. The false delimiter is not consumed by the fork. -/
theorem iterate_to_tail (P:Search) (pre p0 p1:List Phase)
    (params:Word) (F:Nat→Word) (times:Nat→Nat) (L T b l K n:Nat)
    (A B:List Nat) (out:Word) (gB:Good B)
    (hR:Ready false A b L 1 (F 0))
    (hL:∀ i<n,(F i).length+1≤L)
    (ht:∀ i<n,times i<L ∧ times i≤K)
    (hs:∀ i<n,(PCMSearchBuffer.srun P (F i) L (times i)).state=P.q)
    (hy:∀ i<n,(PCMSearchBuffer.srun P (F i) L (times i)).output=F (i+1)):
    let G:=pairRaw (List.replicate n true) params
    ∃ u C,u≤n*budget K L+1 ∧
      iter (step .search (some (code (machine P pre p0 p1))) G)
        (cfg T (forkAt P pre false) 1 b l A B out) u=
      cfg T (tailAt P pre p0 (role false n)) (n+1) b l C B out ∧
      Ready (role false n) C b L (n+1) (F n) := by
  intro G
  have he:∀ i<n,1+i≤G.length ∧ inputSymbol G (1+i)=2:=by
    intro i hi
    simpa [Nat.add_comm,G] using header_true n i params hi
  obtain ⟨u,C,hu,heRun,hReady⟩:=iterate_body P pre p0 p1 false G F times L 1 T b l K n A B out gB hR hL ht hs hy he
  have hfalse:inputSymbol G (n+1)=1:=header_false n params
  have hn:n+1≤G.length+1:=by
    dsimp [G]
    rw [PCMParamPrefix.pair_raw]
    simp [PCMParamPrefix.leftPrefix]
  have gC:=ready_good _ _ _ _ _ _ hReady
  have hFork:=fork_step P pre p0 p1 (role false n) G T (n+1) b l C B out hn gC gB
  rw [hfalse,if_neg (by decide:¬(1:Nat)=2)] at hFork
  refine ⟨u+1,C,by omega,?_,?_⟩
  · rw [iter_add,heRun]
    simpa only [Nat.add_comm 1 n,iter] using hFork
  · simpa only [Nat.add_comm 1 n] using hReady

/-- Source-native polynomial capacity can supply each genuine body
terminal time existentially; the actual cyclic code does not receive
these times as data or consult classical choice. They are only an
external bound/witness for its deterministic verified trajectory. -/
theorem loop_of_capacity (P:Search) (pre p0 p1:List Phase)
    (params:Word) (F:Nat→Word) (L T b l n:Nat)
    (A B:List Nat) (out:Word) (gB:Good B)
    (hR:Ready false A b L 1 (F 0))
    (hL:∀ i≤n,(F i).length+1≤L)
    (hSteps:∀ i<n,∃ t<L,(PCMSearchBuffer.srun P (F i) L t).state=P.q ∧
      (PCMSearchBuffer.srun P (F i) L t).output=F (i+1)):
    let G:=pairRaw (List.replicate n true) params
    ∃ u C,u≤n*budget L L+1 ∧
      iter (step .search (some (code (machine P pre p0 p1))) G)
        (cfg T (forkAt P pre false) 1 b l A B out) u=
      cfg T (tailAt P pre p0 (role false n)) (n+1) b l C B out ∧
      Ready (role false n) C b L (n+1) (F n) := by
  classical
  let times : Nat→Nat := fun i=>if hi:i<n then Classical.choose (hSteps i hi) else 0
  have hAll:∀ i<n,times i<L ∧ (PCMSearchBuffer.srun P (F i) L (times i)).state=P.q ∧
      (PCMSearchBuffer.srun P (F i) L (times i)).output=F (i+1):=by
    intro i hi
    simpa [times,hi] using Classical.choose_spec (hSteps i hi)
  exact iterate_to_tail P pre p0 p1 params F times L T b l L n A B out gB hR
    (fun i hi=>hL i (Nat.le_of_lt hi))
    (fun i hi=>⟨(hAll i hi).1,Nat.le_of_lt (hAll i hi).1⟩)
    (fun i hi=>(hAll i hi).2.1)
    (fun i hi=>(hAll i hi).2.2)

/-- Explicit ordinary polynomial loop budget. The physical tape
capacity is L=(|X|+2)^d; at most |X| bodies give a uniform ordinary
power bound. Constants are absorbed without modifying the source
machine clock semantics. -/
theorem loop_budget (n d:Nat) (X:Word) (hn:n≤X.length) (hd:0<d):
    n*budget ((X.length+2)^d) ((X.length+2)^d)+1 ≤ (X.length+2)^(2*d+10) := by
  let z:=X.length+2
  let L:=z^d
  have hz:2≤z:=by dsimp [z];omega
  have hL:2≤L:=by
    have h:=Nat.pow_le_pow_right (by omega:0<z) (show 1≤d by omega)
    rw [Nat.pow_one] at h
    exact hz.trans h
  have hB:budget L L≤200*L*L:=by unfold budget;nlinarith
  have hN:n≤z:=by dsimp [z];omega
  have hA:n*budget L L≤z*(200*L*L):=
    Nat.mul_le_mul hN hB
  have h200:200≤z^8:=by
    have hh:=Nat.pow_le_pow_left hz 8
    norm_num at hh
    omega
  have hL1:1≤L:=by omega
  have h1:1≤z*(L*L):=by
    exact Nat.mul_le_mul (show 1≤z by omega) (Nat.mul_le_mul hL1 hL1)
  have hA':n*budget L L+1≤201*z*(L*L):=by
    calc
      _ ≤ z*(200*L*L)+1:=by omega
      _ ≤ z*(200*L*L)+z*(L*L):=Nat.add_le_add_left h1 _
      _ = _:=by ring
  have h201:201≤z^9:=by
    have hh:=Nat.pow_le_pow_left hz 9
    norm_num at hh
    omega
  calc
    _ ≤ 201*z*(L*L):=hA'
    _ ≤ z^9*z*(L*L):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h201)
    _ = z^(2*d+10):=by
      dsimp [L]
      rw [←Nat.pow_succ,←Nat.pow_add,←Nat.pow_add]
      congr 1
      omega
end ATG.PaperII.SourceRecursionCyclic
#print axioms ATG.PaperII.SourceRecursionCyclic.iterate_to_tail
#print axioms ATG.PaperII.SourceRecursionCyclic.loop_of_capacity
#print axioms ATG.PaperII.SourceRecursionCyclic.loop_budget
