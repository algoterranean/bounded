import PaperIIPCMTablesTailFull
/-! Genuine external two-field cursor: scan the unary length header,
remember its count on an actual work tape, consume exactly that many
left-field bits while clearing the count, halt at the first right-field
bit (or EOF). The emitting variant produces the exact reusable leftPrefix;
the silent variant repositions an external tail cursor. No supplied
length or precomputed cursor is consulted by the native transition. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMParamPrefix
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good read_good set_good)
open PCMVirtualSector (setD_same setD_ne)
open PCMSearchPhase (run)
open PCMCutoff (iter iter_add)

def leftPrefix (x:Word):Word:=List.replicate x.length true++[false]++x

theorem pair_raw (x u:Word):PCMKernelClosure.pairRaw x u=leftPrefix x++u:=by
  have he:RawParser.pairEncode x u=mark (leftPrefix x++u):=by simp [RawParser.pairEncode,leftPrefix,mark,List.append_assoc]
  unfold PCMKernelClosure.pairRaw
  rw [he,unmark_mark]
  rfl

def bits (M:Bool) (x:Word):Word:=if M then x else []
theorem bits_append (M:Bool) (x y:Word):bits M (x++y)=bits M x++bits M y:=by cases M <;> simp [bits]

def action (M:Bool) (s a w v:Nat):Action:=
  if s=0 then ⟨1,2,w,1,v,1,0⟩
  else if s=1 then
    if a=2 then ⟨1,2,1,2,v,1,if M then 2 else 0⟩
    else if a=1 then ⟨2,2,0,0,v,1,if M then 1 else 0⟩
    else ⟨4,1,w,1,v,1,0⟩
  else if w=1 then
    if a=1 ∨ a=2 then ⟨2,2,0,0,v,1,if M then a else 0⟩
    else ⟨4,1,w,1,v,1,0⟩
  else ⟨3,1,w,1,v,1,0⟩

def spec (M:Bool):Spec where
  q:=3
  action:=action M
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    have hs':s=0∨s=1∨s=2:=by omega
    have ha':a=0∨a=1∨a=2∨a=3:=by omega
    rcases hs' with rfl|rfl|rfl <;> rcases ha' with rfl|rfl|rfl|rfl <;> by_cases h:w=1 <;> cases M <;> simp [action,h,hw,hv]

theorem symbol_prefix (p u:Word) (b:Bool):
    inputSymbol (p++[b]++u) (p.length+1)=bitNat b+1 := by
  have h:(p++[b]++u).getD p.length false=b:=by
    rw [List.getD_append _ _ _ _ (by simp),List.getD_append_right _ _ _ _ (by omega)]
    simp
  unfold inputSymbol
  rw [if_neg (by omega),if_pos (by simp),show p.length+1-1=p.length by omega,h]

theorem start_step (M:Bool) (X:Word) (T l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B):
    step .search (some (code (spec M))) X (cfg T 0 0 0 l A B out)=
      cfg T 1 1 0 l A B out := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by change _<3;omega) (read_good _ _ gA) (read_good _ _ gB)]
  simp [spec,action,inputSymbol,moveInput,moveHead,appendAction]

theorem header_tick (M:Bool) (X:Word) (T i l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B) (ha:inputSymbol X (i+1)=2) (hi:i+1≤X.length):
    step .search (some (code (spec M))) X (cfg T 1 (i+1) i l A B out)=
      cfg T 1 (i+2) (i+1) l (A.set i 1) B (out++bits M [true]) := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by change _<3;omega) (read_good _ _ gA) (read_good _ _ gB)]
  rw [ha]
  cases M <;> simp [spec,action,moveInput,moveHead,Nat.min_eq_right (show i+2≤X.length+1 by omega),appendAction,bits]

theorem header_run (M:Bool) (x u:Word) (T l n:Nat) (A B:List Nat) (out:Word)
    (hn:n≤x.length) (hA:x.length<A.length) (gA:Good A) (gB:Good B):
    ∃ C,Good C ∧ C.length=A.length ∧ (∀ j<n,C.getD j 0=1) ∧
      run (spec M) (leftPrefix x++u) (cfg T 1 1 0 l A B out) n=
        cfg T 1 (n+1) n l C B (out++bits M (List.replicate n true)) := by
  induction n with
  | zero=>exact ⟨A,gA,rfl,by omega,by simp [run,iter,bits]⟩
  | succ n ih=>
    obtain ⟨C,gC,hC,hMarks,hr⟩:=ih (by omega)
    let X:=leftPrefix x++u
    have ha:inputSymbol X (n+1)=2:=by
      have hlen:n+1≤X.length:=by simp [X,leftPrefix];omega
      have hval:X.getD n false=true:=by
        change ((List.replicate x.length true++[false]++x)++u).getD n false=true
        rw [List.getD_append _ _ _ _ (by simp <;> omega),List.getD_append _ _ _ _ (by simp <;> omega),
          List.getD_append _ _ _ _ (by simp <;> omega)]
        simp [List.getD_eq_getElem?_getD,List.getElem?_replicate,show n<x.length by omega]
      unfold inputSymbol
      rw [if_neg (by omega),if_pos hlen,show n+1-1=n by omega,hval]
      decide
    have ht:=header_tick M X T n l C B (out++bits M (List.replicate n true)) gC gB ha (by simp [X,leftPrefix];omega)
    refine ⟨C.set n 1,set_good _ _ _ gC (by decide),by simpa using hC,?_,?_⟩
    · intro j hj
      by_cases he:j=n
      · subst j;exact setD_same _ _ _ (by omega)
      · rw [setD_ne _ _ _ _ (Ne.symm he)]
        exact hMarks j (by omega)
    · change step .search (some (code (spec M))) X (run (spec M) X (cfg T 1 1 0 l A B out) n)=_
      rw [hr,ht,List.replicate_add,bits_append,List.append_assoc]
      rfl

theorem delimiter_tick (M:Bool) (x u:Word) (T l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B):
    step .search (some (code (spec M))) (leftPrefix x++u) (cfg T 1 (x.length+1) x.length l A B out)=
      cfg T 2 (x.length+2) (x.length-1) l (A.set x.length 0) B (out++bits M [false]) := by
  have ha:inputSymbol (leftPrefix x++u) (x.length+1)=1:=by
    have h:=symbol_prefix (List.replicate x.length true) (x++u) false
    simpa [leftPrefix,List.append_assoc,bitNat] using h
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by change _<3;omega) (read_good _ _ gA) (read_good _ _ gB)]
  have hh:x.length+1≤(leftPrefix x).length+u.length:=by simp [leftPrefix] <;> omega
  rw [ha]
  cases M <;> simp [spec,action,moveInput,moveHead,Nat.min_eq_right hh,appendAction,bits]

theorem data_tick (M:Bool) (p u:Word) (b:Bool) (T k l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B) (hMark:A.getD k 0=1):
    step .search (some (code (spec M))) (p++[b]++u) (cfg T 2 (p.length+1) k l A B out)=
      cfg T 2 (p.length+2) (k-1) l (A.set k 0) B (out++bits M [b]) := by
  have ha:=symbol_prefix p u b
  have hh:p.length+2≤(p++[b]++u).length+1:=by simp <;> omega
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by change _<3;omega) (read_good _ _ gA) (read_good _ _ gB)]
  rw [ha,hMark]
  cases b <;> cases M <;> simp [spec,action,bitNat,moveInput,moveHead,Nat.min_eq_right hh,appendAction,bits]

theorem data_stop (M:Bool) (X:Word) (T h l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B) (hz:A.getD 0 0=0) (hh:h≤X.length+1):
    step .search (some (code (spec M))) X (cfg T 2 h 0 l A B out)=cfg T 3 h 0 l A B out := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by change _<3;omega) (read_good _ _ gA) (read_good _ _ gB)]
  have hSet:=PCMRight.set_same A 0
  rw [hz] at hSet
  rw [hz]
  simp [spec,action,moveInput,moveHead,Nat.min_eq_right hh,appendAction,hSet]

theorem data_run (M:Bool) (r p u:Word) (T l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B) (hCap:r.length<A.length)
    (marks:∀ j<r.length,A.getD j 0=1) (hz:r=[]→A.getD 0 0=0):
    ∃ C,Good C ∧ C.length=A.length ∧
      run (spec M) (p++r++u) (cfg T 2 (p.length+1) (r.length-1) l A B out) (r.length+1)=
        cfg T 3 (p.length+r.length+1) 0 l C B (out++bits M r) := by
  induction r generalizing p A out with
  | nil=>
    refine ⟨A,gA,rfl,?_⟩
    simpa [run,iter,bits] using data_stop M (p++u) T (p.length+1) l A B out gA gB (hz rfl) (by simp <;> omega)
  | cons b r ih=>
    let C:=A.set r.length 0
    have gC:Good C:=set_good _ _ _ gA (by decide)
    have hC:C.length=A.length:=by simp [C]
    have hMarks:∀ j<r.length,C.getD j 0=1:=by
      intro j hj
      rw [show C=A.set r.length 0 from rfl,setD_ne _ _ _ _ (by omega)]
      exact marks j (by simp <;> omega)
    have hZero:r=[]→C.getD 0 0=0:=by
      intro he;subst r
      change (A.set 0 0).getD 0 0=0
      exact setD_same _ _ _ (by simp at hCap;omega)
    obtain ⟨D,gD,hD,hDRun⟩:=ih (p++[b]) C (out++bits M [b]) gC (by simp at hCap;omega) hMarks hZero
    have hStep:=data_tick M p (r++u) b T r.length l A B out gA gB (marks r.length (by simp))
    refine ⟨D,gD,hD.trans hC,?_⟩
    unfold run at *
    rw [show (b::r).length+1=1+(r.length+1) by simp <;> omega,iter_add]
    change iter (step .search (some (code (spec M))) (p++b::r++u))
      (step .search (some (code (spec M))) (p++b::r++u) (cfg T 2 (p.length+1) ((b::r).length-1) l A B out)) _=_
    have he:p++b::r++u=p++[b]++(r++u):=by simp [List.append_assoc]
    rw [he]
    simp only [List.length_cons,Nat.add_sub_cancel]
    rw [hStep]
    have hb:bits M (b::r)=bits M [b]++bits M r:=bits_append M [b] r
    rw [hb]
    simpa [C,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hDRun

theorem full_run (M:Bool) (x u:Word) (T l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B) (hCap:x.length<A.length):
    ∃ C,Good C ∧ C.length=A.length ∧
      run (spec M) (leftPrefix x++u) (cfg T 0 0 0 l A B out) (2*x.length+3)=
        cfg T 3 ((leftPrefix x).length+1) 0 l C B (out++bits M (leftPrefix x)) := by
  let X:=leftPrefix x++u
  obtain ⟨C,gC,hC,hMarks,hRun⟩:=header_run M x u T l x.length A B out (by omega) hCap gA gB
  let D:=C.set x.length 0
  have gD:Good D:=set_good _ _ _ gC (by decide)
  have hD:D.length=A.length:=by simp [D,hC]
  have hMarks':∀ j<x.length,D.getD j 0=1:=by
    intro j hj
    rw [show D=C.set x.length 0 from rfl,setD_ne _ _ _ _ (by omega)]
    exact hMarks j hj
  have hZero:x=[]→D.getD 0 0=0:=by
    intro he
    have h:=setD_same C 0 0 (by omega)
    simpa only [D,he,List.length_nil] using h
  let p:=List.replicate x.length true++[false]
  have hp:p.length=x.length+1:=by simp [p]
  obtain ⟨E,gE,hE,hERun⟩:=data_run M x p u T l D B (out++bits M (List.replicate x.length true)++bits M [false])
    gD gB (by omega) hMarks' hZero
  have hStep:=delimiter_tick M x u T l C B (out++bits M (List.replicate x.length true)) gC gB
  refine ⟨E,gE,hE.trans hD,?_⟩
  unfold run at *
  let g:=step .search (some (code (spec M))) X
  let c0:=cfg T 0 0 0 l A B out
  have h1:iter g c0 (1+x.length)=cfg T 1 (x.length+1) x.length l C B (out++bits M (List.replicate x.length true)):=by
    rw [iter_add,iter,iter]
    change iter g (g c0) _=_
    rw [show g c0=cfg T 1 1 0 l A B out from start_step M X T l A B out gA gB]
    exact hRun
  have h2:iter g c0 (1+x.length+1)=cfg T 2 (x.length+2) (x.length-1) l D B (out++bits M (List.replicate x.length true)++bits M [false]):=by
    rw [iter,h1]
    exact hStep
  change iter g c0 _=_
  rw [show 2*x.length+3=(1+x.length+1)+(x.length+1) by omega,iter_add,h2]
  cases M <;> simpa [g,X,p,leftPrefix,hp,D,bits,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hERun

#print axioms pair_raw
#print axioms bits_append
#print axioms symbol_prefix
#print axioms start_step
#print axioms header_tick
#print axioms header_run
#print axioms delimiter_tick
#print axioms data_tick
#print axioms data_stop
#print axioms data_run
#print axioms full_run
end ATG.PaperII.PCMParamPrefix
