import PaperIIPCMSourceSimulator

/-! Actual source trajectory simulation by the compressed physical
one-work tape controller. Each simulated source step uses genuine
decoded full native table action. This theorem tracks the exact number
of source steps and the physical elapsed bound from a supplied packed
initial representation; it does not claim the controller itself stops
at that source cutoff without a timer. -/
namespace ATG.PaperII.PCMSimulatedPrefix
open PaperI.Native PCMVirtualSector PCMDecisionCounter
open PCMFiveSector (Packed offset scanValue)
open PCMFiveWrites (heads vals editAll)
open PCMSourceSimulator (Source dest spec rowId sourceRow writes)
open PCMClockSplice (Good read_good set_good zeroTape zero_good)
open PCMCutoff (iter iter_add)

def H (c : Config) : Nat→Nat := fun i=>c.workHeads.getD i 0
def D (c : Config) : Nat→Nat→Nat := fun i j=>(c.workCells.getD i []).getD j 0

def srcRun (P : Source) (F : ATG.PaperII.Word) (L t : Nat) : Config :=
  iter (step .decision (some (PCMDecisionFull.code P)) F)
    (initial .decision (some (PCMDecisionFull.code P)) L) t

theorem shape (P : Source) (F : ATG.PaperII.Word) (L t : Nat) :
    ∃ s x k l m n p A B C E G,
      srcRun P F L t=PCMDecisionFull.cfg s x k l m n p A B C E G ∧
      s≤P.q+1 ∧ x≤F.length+1 ∧ k≤t ∧ l≤t ∧ m≤t ∧ n≤t ∧ p≤t ∧
      A.length=L+1 ∧ B.length=L+1 ∧ C.length=L+1 ∧ E.length=L+1 ∧ G.length=L+1 ∧
      Good A ∧ Good B ∧ Good C ∧ Good E ∧ Good G := by
  induction t with
  | zero =>
    refine ⟨0,0,0,0,0,0,0,zeroTape L,zeroTape L,zeroTape L,zeroTape L,zeroTape L,?_,by omega,
      by omega,by omega,by omega,by omega,by omega,by omega,by simp [zeroTape],by simp [zeroTape],
      by simp [zeroTape],by simp [zeroTape],by simp [zeroTape],zero_good L,zero_good L,zero_good L,zero_good L,zero_good L⟩
    unfold srcRun
    rw [iter,PCMDecisionFull.initial_cfg]
    rfl
  | succ t ih =>
    obtain ⟨s,x,k,l,m,n,p,A,B,C,E,G,he,hs,hx,hk,hl,hm,hn,hp,hAl,hBl,hCl,hEl,hGl,hA,hB,hC,hE,hG⟩:=ih
    by_cases hLive:s<P.q
    · let a:=P.action s (inputSymbol F x) (A.getD k 0) (B.getD l 0) (C.getD m 0) (E.getD n 0) (G.getD p 0)
      obtain ⟨hd,hi,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=P.legal s _ _ _ _ _ _ hLive
        (inputSymbol_bound _ _) (read_good _ _ hA) (read_good _ _ hB) (read_good _ _ hC) (read_good _ _ hE) (read_good _ _ hG)
      refine ⟨a.dest,moveInput F.length x a.inputMove,moveHead k a.move1,moveHead l a.move2,moveHead m a.move3,
        moveHead n a.move4,moveHead p a.move5,A.set k a.write1,B.set l a.write2,C.set m a.write3,E.set n a.write4,G.set p a.write5,
        ?_,hd,moveInput_bound _ _ _,?_,?_,?_,?_,?_,by simpa using hAl,by simpa using hBl,by simpa using hCl,
        by simpa using hEl,by simpa using hGl,set_good _ _ _ hA h1,set_good _ _ _ hB h3,
        set_good _ _ _ hC h5,set_good _ _ _ hE h7,set_good _ _ _ hG h9⟩
      · change step .decision (some (PCMDecisionFull.code P)) F (srcRun P F L t)=_
        rw [he,PCMDecisionFull.step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hLive
          (read_good _ _ hA) (read_good _ _ hB) (read_good _ _ hC) (read_good _ _ hE) (read_good _ _ hG)]
      · exact (moveHead_unit h2).1.trans (by omega)
      · exact (moveHead_unit h4).1.trans (by omega)
      · exact (moveHead_unit h6).1.trans (by omega)
      · exact (moveHead_unit h8).1.trans (by omega)
      · exact (moveHead_unit h10).1.trans (by omega)
    · refine ⟨s,x,k,l,m,n,p,A,B,C,E,G,?_,hs,hx,by omega,by omega,by omega,by omega,by omega,
        hAl,hBl,hCl,hEl,hGl,hA,hB,hC,hE,hG⟩
      change step .decision (some (PCMDecisionFull.code P)) F (srcRun P F L t)=_
      rw [he]
      exact terminal_frozen (show (PCMDecisionFull.code P).q≤(PCMDecisionFull.cfg s x k l m n p A B C E G).state by
        change P.q≤s;omega)

theorem head_bound (P : Source) (F : ATG.PaperII.Word) (L t i : Nat) (hi:i<5) :
    H (srcRun P F L t) i≤t := by
  obtain ⟨s,x,k,l,m,n,p,A,B,C,E,G,he,hs,hx,hk,hl,hm,hn,hp,rest⟩:=shape P F L t
  rw [he]
  have hc:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> simpa [H,PCMDecisionFull.cfg]

theorem cell_update (A : List Nat) (k w j : Nat) (hk:k<A.length) :
    (A.set k w).getD j 0=update (fun i=>A.getD i 0) k w j := by
  unfold update
  by_cases he:j=k
  · subst j
    rw [if_pos rfl,setD_same _ _ _ hk]
  · rw [if_neg he,setD_ne _ _ _ _ (Ne.symm he)]

theorem source_relation (P : Source) (F : ATG.PaperII.Word) (L t : Nat)
    (ht:t<L) (hs:(srcRun P F L t).state<P.q) :
    let c:=srcRun P F L t
    let c':=srcRun P F L (t+1)
    let r:=rowId c.state (inputSymbol F c.inputHead) (scanValue (H c) (D c) 5)
    let W:=writes P r
    c'.state=(sourceRow P r).dest ∧ c'.inputHead=moveInput F.length c.inputHead (sourceRow P r).inputMove ∧
      (∀ i<5,H c' i=heads W (H c) 5 i) ∧
      (∀ i<5,∀ j≤L,D c' i j=vals W (H c) (D c) 5 i j) ∧
      (∀ i<5,moveHead (H c i) (W.dir i)≤L) := by
  intro c c' r W
  obtain ⟨s,x,k,l,m,n,p,A,B,C,E,G,he,hs',hx,hk,hl,hm,hn,hp,hAl,hBl,hCl,hEl,hGl,hA,hB,hC,hE,hG⟩:=shape P F L t
  have hC0:c=PCMDecisionFull.cfg s x k l m n p A B C E G:=he
  have hLive:s<P.q:=by simpa [he,PCMDecisionFull.cfg] using hs
  have hrd:∀ i<5,D c i (H c i)<3:=by
    intro i hi
    rw [hC0]
    have hc:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl
    · exact read_good _ _ hA
    · exact read_good _ _ hB
    · exact read_good _ _ hC
    · exact read_good _ _ hE
    · exact read_good _ _ hG
  have hscan : ∀ i≤5,scanValue (H c) (D c) i<3^i := by
    intro i hi
    induction i with
    | zero=>simp [scanValue]
    | succ i ih=>
      rw [scanValue,Nat.pow_succ]
      have hd:=hrd i (by omega)
      have h' := ih (by omega)
      omega
  have hscan5:scanValue (H c) (D c) 5<243:=hscan 5 (by decide)
  have hr0:r<972*P.q:=by
    dsimp [r,rowId];rw [hC0]
    change 972*s+243*inputSymbol F x+scanValue (H (PCMDecisionFull.cfg s x k l m n p A B C E G)) (D (PCMDecisionFull.cfg s x k l m n p A B C E G)) 5<_
    have ha:=inputSymbol_bound F x
    rw [hC0] at hscan5
    omega
  let a:=P.action s (inputSymbol F x) (A.getD k 0) (B.getD l 0) (C.getD m 0) (E.getD n 0) (G.getD p 0)
  have hrow:sourceRow P r=a:=by
    have hw:=PCMSourceSimulator.source_row_exact P F c.state c.inputHead (H c) (D c) hscan5 hrd
    change sourceRow P r=_
    rw [hC0] at hw
    unfold r; rw [hC0]; exact hw
  have he':c'=PCMDecisionFull.cfg a.dest (moveInput F.length x a.inputMove)
      (moveHead k a.move1) (moveHead l a.move2) (moveHead m a.move3) (moveHead n a.move4) (moveHead p a.move5)
      (A.set k a.write1) (B.set l a.write2) (C.set m a.write3) (E.set n a.write4) (G.set p a.write5) := by
    change step .decision (some (PCMDecisionFull.code P)) F c=_
    rw [hC0,PCMDecisionFull.step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hLive
      (read_good _ _ hA) (read_good _ _ hB) (read_good _ _ hC) (read_good _ _ hE) (read_good _ _ hG)]
  refine ⟨by rw [he',hrow];rfl,by rw [he',hrow,hC0];rfl,?_,?_,?_⟩
  · intro i hi
    rw [he',hC0]
    have hc:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp [H,PCMDecisionFull.cfg,heads,W,writes,hr0,hrow]
  · intro i hi j hj
    rw [he',hC0]
    have hc:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl <;>
      simp only [D,H,PCMDecisionFull.cfg,vals,W,writes,if_pos hr0,hrow,List.getD_cons_zero,List.getD_cons_succ] <;>
      simp only [show 0<5 by decide,show 1<5 by decide,show 2<5 by decide,show 3<5 by decide,show 4<5 by decide,
        if_true,if_false,show ¬1=0 by decide,show ¬2=0 by decide,show ¬2=1 by decide,show ¬3=0 by decide,
        show ¬3=1 by decide,show ¬3=2 by decide,show ¬4=0 by decide,show ¬4=1 by decide,show ¬4=2 by decide,show ¬4=3 by decide] <;>
      apply cell_update <;> omega
  · intro i hi
    have heq : H c' i=heads W (H c) 5 i := by
      rw [he',hC0]
      have hc:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp [H,PCMDecisionFull.cfg,heads,W,writes,hr0,hrow]
    rw [heads,if_pos hi] at heq
    rw [←heq]
    exact (head_bound P F L (t+1) i hi).trans (by omega)

theorem packed_congr {A : List Nat} {b L : Nat} {H H' : Nat→Nat} {D D' : Nat→Nat→Nat}
    (pack:Packed A b L H D) (hH:∀ i<5,H i=H' i) (hD:∀ i<5,∀ j≤L,D i j=D' i j) :
    Packed A b L H' D' := by
  intro i hi
  have S:=pack i hi
  rw [←hH i hi]
  exact ⟨S.head,S.room,S.left,S.right,S.flags,fun j hj=>(S.cells j hj).trans (hD i hi j hj),S.good⟩

/-- Exactly n source-native transitions in the actual physical
one-work-table trajectory, at an old source capacity L. Source terminal
states freeze; when already terminal, the same physical accepted/rejected
configuration witnesses all later source prefixes. This is a simulation
theorem, not yet an internally clocked stopping implementation. -/
theorem simulate_prefix (P : Source) (F : ATG.PaperII.Word) (T b L n : Nat) (A : List Nat)
    (pack:Packed A b L (fun _=>0) (fun _ _=>0)) (hn:n≤L) :
    ∃ u B, u≤n*(40*L+152) ∧
      iter (step .decision (some (code (spec P))) F) (cfg T 0 0 b A) u=
        cfg T (dest P (srcRun P F L n).state) (srcRun P F L n).inputHead b B ∧
      Packed B b L (H (srcRun P F L n)) (D (srcRun P F L n)) := by
  induction n with
  | zero =>
    refine ⟨0,A,by simp,?_,?_⟩
    · have h0 : (srcRun P F L 0)=initial .decision (some (PCMDecisionFull.code P)) L:=rfl
      rw [h0,PCMDecisionFull.initial_cfg]
      simp [PCMDecisionFull.cfg,dest,PCMSourceSimulator.readBase,P.pos,iter]
    · apply packed_congr pack
      · intro i hi
        change 0=H (initial .decision (some (PCMDecisionFull.code P)) L) i
        rw [PCMDecisionFull.initial_cfg]
        have hc:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by omega
        rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl
      · intro i hi j hj
        change 0=D (initial .decision (some (PCMDecisionFull.code P)) L) i j
        rw [PCMDecisionFull.initial_cfg]
        have hc:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4:=by omega
        rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp [D,PCMDecisionFull.cfg]
  | succ n ih =>
    obtain ⟨u,B,hu,hr,hpack⟩:=ih (by omega)
    let c:=srcRun P F L n
    let c':=srcRun P F L (n+1)
    by_cases hs:c.state<P.q
    · have rel:=source_relation P F L n (by omega) hs
      let r:=rowId c.state (inputSymbol F c.inputHead) (scanValue (H c) (D c) 5)
      let W:=writes P r
      obtain ⟨hstate,hinput,hhead,hdata,hmoves⟩:=rel
      obtain ⟨s,x,k,l,m,p,q,A1,B1,C1,E1,G1,he,hs',hx,rest⟩:=shape P F L n
      have hbound:c.inputHead≤F.length+1:=by change (srcRun P F L n).inputHead≤F.length+1; rw [he]; exact hx
      obtain ⟨t,ht,hstep,hp⟩:=PCMSourceSimulator.simulated_step P F T c.state c.inputHead b L
        B (H c) (D c) hpack hs hbound hmoves
      refine ⟨u+t,editAll W b L (H c) B 5,by rw [Nat.succ_mul];omega,?_,?_⟩
      rw [iter_add,hr]
      change iter (step .decision (some (code (spec P))) F) (cfg T (dest P c.state) c.inputHead b B) t=_
      rw [dest,if_pos hs,hstep,←hstate,←hinput]
      exact packed_congr hp (fun i hi=>(hhead i hi).symm) (fun i hi j hj=>(hdata i hi j hj).symm)
    · have hf:c'=c:=by
        change step .decision (some (PCMDecisionFull.code P)) F c=c
        exact terminal_frozen (show (PCMDecisionFull.code P).q≤c.state by change P.q≤c.state;omega)
      refine ⟨u,B,by rw [Nat.succ_mul];omega,?_,?_⟩
      · change iter (step .decision (some (code (spec P))) F) (cfg T 0 0 b A) u=
          cfg T (dest P c'.state) c'.inputHead b B
        rw [hf];exact hr
      · change Packed B b L (H c') (D c')
        rw [hf];exact hpack

#print axioms source_relation
#print axioms simulate_prefix
end ATG.PaperII.PCMSimulatedPrefix
