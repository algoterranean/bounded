import PaperIIPCMSearchTwin

/-! A genuine native finite-control observer of the first emitted bit of
any normalized, genuinely terminating search source. Both work tapes
and the original input motions are preserved at every source step.
The new decision terminal is reached only after the actual old terminal. -/
namespace ATG.PaperII.PCMFirstBit
open PaperI.Native PCMKernelClosure
open PCMClockSplice (Good zeroTape zero_good read_good set_good)
open PCMCutoff (iter iter_add)
abbrev SSpec:=PCMSearchTwin.Spec
abbrev DSpec:=PCMDecisionTwin.Spec
abbrev scfg:=PCMSearchTwin.cfg
abbrev dcfg:=PCMDecisionTwin.cfg

def baseRun (P : SSpec) (F : Word) (T n : Nat) : Config :=
  iter (step .search (some (PCMSearchTwin.code P)) F)
    (scfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) n

def TotalRaw (f : Word→Word) : Prop :=
  ∃ (P : SSpec)(d : Nat),0<d ∧
    ∀ F T,(F.length+2)^d≤T→ ∃ t≤(F.length+2)^d,
      (baseRun P F T t).state=P.q ∧ (baseRun P F T t).output=f F

def tag : Word→Nat
  | []=>0
  | b::_=>if b then 2 else 1

theorem tag_bound (out : Word) : tag out<3 := by cases out with
  | nil=>decide
  | cons b w=>cases b <;> simp [tag]

theorem tag_append (out : Word) (p : Nat) (hp:p<3) :
    tag (out++appendAction .search p)=(if tag out=0 then p else tag out) := by
  have hc:p=0 ∨ p=1 ∨ p=2:=by omega
  cases out with
  | nil=>rcases hc with rfl|rfl|rfl <;> decide
  | cons b out=>cases b <;> simp [tag]

def q (P : SSpec) := 3*(P.q+2)

def action (P : SSpec) (s a w v : Nat) : PCMDecisionTwin.Action :=
  if s/3<P.q then
    let r:=P.action (s/3) a w v
    ⟨3*r.dest+(if s%3=0 then r.out else s%3),r.inputMove,r.write,r.workMove,r.write2,r.workMove2⟩
  else
    ⟨if s/3=P.q ∧ s%3=2 then q P else q P+1,1,w,1,v,1⟩

def spec (P : SSpec) : DSpec where
  q:=q P
  action:=action P
  pos:=by unfold q;omega
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=P.legal _ _ _ _ h ha hw hv
      have hp:s%3<3:=by omega
      simp [hi,h1,h2,h3,h4]
      unfold q
      split <;> omega
    · simp [hw,hv];split <;> omega

def drun (P : SSpec) (F : Word) (T n : Nat) : Config :=
  iter (step .decision (some (PCMDecisionTwin.code (spec P))) F)
    (dcfg T 0 0 0 0 (zeroTape T) (zeroTape T)) n

theorem mirror_prefix (P : SSpec) (F : Word) (T n : Nat)
    (live:∀ j<n,(baseRun P F T j).state<P.q) :
    ∃ s h k l A B out,
      baseRun P F T n=scfg T s h k l A B out ∧
      drun P F T n=dcfg T (3*s+tag out) h k l A B ∧
      h≤F.length+1 ∧ Good A ∧ Good B := by
  induction n with
  | zero=>exact ⟨0,0,0,0,zeroTape T,zeroTape T,[],rfl,rfl,by omega,zero_good _,zero_good _⟩
  | succ n ih=>
    obtain ⟨s,h,k,l,A,B,out,ho,hr,hh,gA,gB⟩:=ih (fun j hj=>live j (by omega))
    have hl:=live n (by omega)
    rw [ho] at hl
    change s<P.q at hl
    let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
    obtain ⟨hd,hi,h1,h2,h3,h4,hO⟩:=P.legal s _ _ _ hl (inputSymbol_bound _ _) (read_good _ _ gA) (read_good _ _ gB)
    refine ⟨r.dest,moveInput F.length h r.inputMove,moveHead k r.workMove,moveHead l r.workMove2,
      A.set k r.write,B.set l r.write2,out++appendAction .search r.out,?_,?_,moveInput_bound _ _ _,set_good _ _ _ gA h1,set_good _ _ _ gB h3⟩
    · change step .search (some (PCMSearchTwin.code P)) F (baseRun P F T n)=_
      rw [ho,PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hl (read_good _ _ gA) (read_good _ _ gB)]
    · change step .decision (some (PCMDecisionTwin.code (spec P))) F (drun P F T n)=_
      rw [hr]
      have hp:=tag_bound out
      have hq:3*s+tag out<(spec P).q:=by change 3*s+tag out<q P;unfold q;omega
      rw [PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hq (read_good _ _ gA) (read_good _ _ gB)]
      have he:(3*s+tag out)/3=s:=by omega
      have hm:(3*s+tag out)%3=tag out:=by omega
      simp only [spec,action,he,hm,if_pos hl]
      rw [tag_append out r.out hO]

theorem finish (P : SSpec) (F : Word) (T n : Nat) (b : Bool) (w : Word)
    (hs:(baseRun P F T n).state=P.q) (ho:(baseRun P F T n).output=b::w) :
    ∃ t h k l A B,t≤n+1 ∧
      drun P F T t=dcfg T (if b then (spec P).q else (spec P).q+1) h k l A B := by
  let E:=fun j=>P.q≤(baseRun P F T j).state
  have hE:∃ j,E j:=⟨n,by dsimp [E];rw [hs]⟩
  let j:=Nat.find hE
  have hj:j≤n:=Nat.find_min' hE (by dsimp [E];rw [hs])
  have hJ:E j:=Nat.find_spec hE
  have pre:∀ i<j,(baseRun P F T i).state<P.q:=by
    intro i hi
    have hn:=Nat.find_min hE hi
    dsimp [E] at hn;omega
  have he:baseRun P F T n=baseRun P F T j:=by
    unfold baseRun
    rw [show n=j+(n-j) by omega,iter_add]
    change iter (step .search (some (PCMSearchTwin.code P)) F) (baseRun P F T j) (n-j)=_
    generalize n-j=z
    induction z with
    | zero=>rfl
    | succ z ih=>rw [iter,ih];exact terminal_frozen hJ
  obtain ⟨s,h,k,l,A,B,out,hcfg,hr,hh,gA,gB⟩:=mirror_prefix P F T j pre
  rw [he,hcfg] at hs ho
  change s=P.q at hs
  change out=b::w at ho
  have hq:3*s+tag out<(spec P).q:=by
    change 3*s+tag out<q P;unfold q; rw [hs];have:=tag_bound out;omega
  have hp:=tag_bound out
  have hd:(3*s+tag out)/3=s:=by omega
  have hm:(3*s+tag out)%3=tag out:=by omega
  refine ⟨j+1,h,k,l,A,B,by omega,?_⟩
  change step .decision (some (PCMDecisionTwin.code (spec P))) F (drun P F T j)=_
  rw [hr,PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hq (read_good _ _ gA) (read_good _ _ gB)]
  simp only [spec,action,hd,hm]
  rw [hs]
  simp only [Nat.lt_irrefl,if_false,ho,tag]
  cases b <;> simp [moveInput,moveHead,hh]

theorem from_total_singleton (f : Word→Bool)
    (hF:TotalRaw (fun F=>mark [f F])) : BRep f := by
  obtain ⟨P,d,hd,hP⟩:=hF
  refine ⟨PCMDecisionTwin.routine (spec P) d,fun F=>?_⟩
  let b:=F.length+2
  let T:=b^(d+1)
  have hb:2≤b:=by dsimp [b];omega
  have hT:b^d+1≤T:=by
    dsimp [T]
    rw [Nat.pow_succ]
    have hp:0<b^d:=Nat.pow_pos (by omega)
    have hm:=Nat.mul_le_mul_left (b^d) hb
    omega
  obtain ⟨n,hn,hs,ho⟩:=hP F T (by change b^d≤T;omega)
  change n≤b^d at hn
  change (baseRun P F T n).output=f F::[true] at ho
  obtain ⟨t,h,k,l,A,B,ht,hr⟩:=finish P F T n (f F) [true] hs ho
  have htT:t≤T:=by omega
  exact PCMDecisionTwin.routine_correct (spec P) d F t h k l A B (f F) htT hr

/-- This exact interface theorem isolates the only newly needed
primitive from previously proved raw normalization, Boolean-word
conversion, and ordinary word composition. -/
theorem boolComp_of_native_closures
    (normalize : ∀ f, WRep f → TotalRaw (fun F=>mark (f F)))
    (bw : ∀ f, BRep f → WRep (fun F=>asBit (f F)))
    (wc : ∀ f g, WRep f → WRep g → WRep (fun F=>f (g F)))
    (f : Word→Bool) (g : Word→Word) (hf:BRep f) (hg:WRep g) :
    BRep (fun F=>f (g F)) :=
  from_total_singleton _ (normalize _ (wc _ _ (bw f hf) hg))

#print axioms boolComp_of_native_closures
#print axioms mirror_prefix
#print axioms finish
#print axioms from_total_singleton
end ATG.PaperII.PCMFirstBit
