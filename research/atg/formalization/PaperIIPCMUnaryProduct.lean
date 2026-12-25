import Mathlib.Tactic.Linarith
import PaperIIPCMRight

/-! Actual native multiplication of two unary supplied lengths. The raw
format is true^a ++ false :: tail; output is true^(a*tail.length).
The input is never interpreted as a variable-width binary number.
A unary work counter is scanned down and back once per tail bit.
Missing delimiter has exact logical-empty default. -/
namespace ATG.PaperII.PCMUnaryProduct
set_option linter.unusedSimpArgs false
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure PCMCounter
open PCMCutoff (iter iter_add)
open PCMRight (tape tape_read tape_init tape_push bit_at wall_at set_same)

def unaryProduct (F:Word) : Word :=
  match RawParser.readUnaryHeader F with
  | none=>[]
  | some (a,tail)=>List.replicate (a*tail.length) true

def action (s a w:Nat) : Action :=
  if s=0 then
    if a=0 then ⟨0,2,2,2,0⟩
    else if a=2 then ⟨0,2,1,2,0⟩
    else if a=1 then ⟨1,2,w,0,0⟩
    else ⟨4,1,w,1,2⟩
  else if s=1 then
    if a=3 then ⟨4,1,w,1,2⟩
    else ⟨2,1,w,1,0⟩
  else if s=2 then
    if w=1 then ⟨2,1,w,0,2⟩
    else ⟨3,1,w,2,0⟩
  else
    if w=1 then ⟨3,1,w,2,0⟩
    else ⟨1,2,w,0,0⟩

def spec : PCMCounter.Spec where
  q:=4
  action:=action
  pos:=by decide
  legal:=by
    intro s a w hs ha hw
    have hss:s=0 ∨ s=1 ∨ s=2 ∨ s=3:=by omega
    have haa:a=0 ∨ a=1 ∨ a=2 ∨ a=3:=by omega
    have hww:w=0 ∨ w=1 ∨ w=2:=by omega
    rcases hss with rfl|rfl|rfl|rfl <;> rcases haa with rfl|rfl|rfl|rfl <;>
      rcases hww with rfl|rfl|rfl <;> decide

theorem start (F:Word) (T:Nat) :
    step .search (some (code spec)) F (cfg T 0 0 0 (List.replicate (T+1) 0) [])=
      cfg T 0 1 1 (tape T 0) [] := by
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by simp)]
  simp [spec,action,inputSymbol,moveInput,moveHead,appendAction,tape_init]

theorem push (F:Word) (T i:Nat) (hi:i<F.length) (hbit:F[i]=true) (hT:i<T) :
    step .search (some (code spec)) F (cfg T 0 (i+1) (i+1) (tape T i) [])=
      cfg T 0 (i+2) (i+2) (tape T (i+1)) [] := by
  have hw:(tape T i).getD (i+1) 0=0 := by rw [tape_read _ _ _ (by omega)];simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw];decide),hw,bit_at F i hi,hbit]
  simp [spec,action,bitNat,moveInput,moveHead,appendAction,tape_push T i hT,
    Nat.min_eq_right (show i+1≤F.length by omega)]

theorem delimiter (F:Word) (T i:Nat) (hi:i<F.length) (hbit:F[i]=false) (hT:i<T) :
    step .search (some (code spec)) F (cfg T 0 (i+1) (i+1) (tape T i) [])=
      cfg T 1 (i+2) i (tape T i) [] := by
  have hw:(tape T i).getD (i+1) 0=0 := by rw [tape_read _ _ _ (by omega)];simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw];decide),bit_at F i hi,hbit]
  simp [spec,action,bitNat,moveInput,moveHead,appendAction,
    Nat.min_eq_right (show i+1≤F.length by omega)]

theorem header_scan (F:Word) (T i:Nat) (hi:i≤F.length) (hT:i≤T)
    (h:∀ j : Nat, j < i → F.getD j false=true) :
    iter (step .search (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) []) (i+1)=
      cfg T 0 (i+1) (i+1) (tape T i) [] := by
  induction i with
  | zero=>simpa [iter] using start F T
  | succ i ih=>
    rw [iter,ih (by omega) (by omega) (fun j hj=>h j (by omega))]
    apply push F T i (by omega) _ (by omega)
    have hi':i<F.length:=by omega
    simpa [List.getD_eq_getElem?_getD,hi'] using h i (by omega)

theorem missing_delimiter (F:Word) (T:Nat) (hT:F.length<T) :
    step .search (some (code spec)) F (cfg T 0 (F.length+1) (F.length+1) (tape T F.length) [])=
      cfg T 4 (F.length+1) (F.length+1) (tape T F.length) [true] := by
  have hw:(tape T F.length).getD (F.length+1) 0=0 := by
    rw [tape_read _ _ _ (by omega)];simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw];decide),wall_at]
  simp [spec,action,moveInput,moveHead,appendAction]

theorem enter (F:Word) (T a h:Nat) (out:Word) (hh:0<h) (hF:h≤F.length) (hT:a≤T) :
    step .search (some (code spec)) F (cfg T 1 h a (tape T a) out)=
      cfg T 2 h a (tape T a) out := by
  have hw:(tape T a).getD a 0<3 := by rw [tape_read _ _ _ hT]; split <;> simp
  have hi:h-1<F.length := by omega
  have he:inputSymbol F h=bitNat F[h-1]+1 := by
    have e:=bit_at F (h-1) hi
    simpa [show h-1+1=h by omega] using e
  rw [step_live _ _ _ _ _ _ _ _ (by decide) hw,he]
  cases hb:F[h-1] <;> simp [spec,action,bitNat,moveInput,moveHead,appendAction,Nat.min_eq_right (by omega : h≤F.length+1),set_same]

theorem descend (F:Word) (T a h k:Nat) (out:Word) (hk:0<k) (ha:k≤a) (hT:a≤T) (hh:h≤F.length+1) :
    step .search (some (code spec)) F (cfg T 2 h k (tape T a) out)=
      cfg T 2 h (k-1) (tape T a) (out++[true]) := by
  have hw:(tape T a).getD k 0=1 := by rw [tape_read _ _ _ (ha.trans hT)]; simp [show k≠0 by omega,ha]
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw];decide),hw]
  have he:(tape T a).set k 1=tape T a := by rw [←hw,set_same]
  simp [spec,action,moveInput,moveHead,appendAction,Nat.min_eq_right hh,he]

theorem descent (F:Word) (T a h k:Nat) (out:Word) (hk:k≤a) (hT:a≤T) (hh:h≤F.length+1) :
    iter (step .search (some (code spec)) F) (cfg T 2 h a (tape T a) out) k=
      cfg T 2 h (a-k) (tape T a) (out++List.replicate k true) := by
  induction k with
  | zero=>simp [iter]
  | succ k ih=>
    rw [iter,ih (by omega),descend F T a h (a-k) _ (by omega) (by omega) hT hh]
    rw [show a-k-1=a-(k+1) by omega,List.append_assoc,show List.replicate k true ++ [true]=List.replicate (k+1) true by rw [List.replicate_add]; rfl]

theorem origin_turn (F:Word) (T a h:Nat) (out:Word) (hh:h≤F.length+1) :
    step .search (some (code spec)) F (cfg T 2 h 0 (tape T a) out)=
      cfg T 3 h 1 (tape T a) out := by
  have hw:(tape T a).getD 0 0=2:=by simp [tape,List.getD_eq_getElem?_getD,List.getElem?_range]
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw];decide),hw]
  have he:(tape T a).set 0 2=tape T a:=by rw [←hw,set_same]
  simp [spec,action,moveInput,moveHead,appendAction,Nat.min_eq_right hh,he]

theorem ascend (F:Word) (T a h k:Nat) (out:Word) (hk:0<k) (ha:k≤a) (hT:a≤T) (hh:h≤F.length+1) :
    step .search (some (code spec)) F (cfg T 3 h k (tape T a) out)=
      cfg T 3 h (k+1) (tape T a) out := by
  have hw:(tape T a).getD k 0=1 := by rw [tape_read _ _ _ (ha.trans hT)]; simp [show k≠0 by omega,ha]
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw];decide),hw]
  have he:(tape T a).set k 1=tape T a:=by rw [←hw,set_same]
  simp [spec,action,moveInput,moveHead,appendAction,Nat.min_eq_right hh,he]

theorem ascent (F:Word) (T a h k:Nat) (out:Word) (hk:k≤a) (hT:a≤T) (hh:h≤F.length+1) :
    iter (step .search (some (code spec)) F) (cfg T 3 h 1 (tape T a) out) k=
      cfg T 3 h (k+1) (tape T a) out := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [iter,ih (by omega)]
    exact ascend F T a h (k+1) out (by omega) (by omega) hT hh

theorem next_input (F:Word) (T a h:Nat) (out:Word) (hh:h≤F.length) (hT:a<T) :
    step .search (some (code spec)) F (cfg T 3 h (a+1) (tape T a) out)=
      cfg T 1 (h+1) a (tape T a) out := by
  have hw:(tape T a).getD (a+1) 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw];decide),hw]
  have he:(tape T a).set (a+1) 0=tape T a := by rw [←hw,set_same]
  simp [spec,action,moveInput,moveHead,appendAction,he,Nat.min_eq_right (by omega : h+1≤F.length+1)]

theorem one_round (F:Word) (T a h:Nat) (out:Word) (hh:0<h) (hF:h≤F.length) (hT:a<T) :
    iter (step .search (some (code spec)) F) (cfg T 1 h a (tape T a) out) (2*a+3)=
      cfg T 1 (h+1) a (tape T a) (out++List.replicate a true) := by
  let f:=step .search (some (code spec)) F
  have he:iter f (cfg T 1 h a (tape T a) out) 1=cfg T 2 h a (tape T a) out := by
    rw [show (1:Nat)=0+1 by decide,iter,iter]
    exact enter F T a h out hh hF hT.le
  have ht:iter f (cfg T 2 h 0 (tape T a) (out++List.replicate a true)) 1=
      cfg T 3 h 1 (tape T a) (out++List.replicate a true) := by
    rw [show (1:Nat)=0+1 by decide,iter,iter]
    exact origin_turn F T a h _ (by omega)
  have hn:iter f (cfg T 3 h (a+1) (tape T a) (out++List.replicate a true)) 1=
      cfg T 1 (h+1) a (tape T a) (out++List.replicate a true) := by
    rw [show (1:Nat)=0+1 by decide,iter,iter]
    exact next_input F T a h _ hF hT
  change iter f _ _=_
  rw [show 2*a+3=1+a+1+a+1 by omega,iter_add,iter_add,iter_add,iter_add,he,
    descent F T a h a out le_rfl hT.le (by omega),Nat.sub_self,ht,
    ascent F T a h a _ le_rfl hT.le (by omega),hn]

theorem multiply_rounds (F:Word) (T a h m:Nat) (hh:0<h) (hF:h+m≤F.length+1) (hT:a<T) :
    iter (step .search (some (code spec)) F) (cfg T 1 h a (tape T a) []) ((2*a+3)*m)=
      cfg T 1 (h+m) a (tape T a) (List.replicate (a*m) true) := by
  induction m with
  | zero=>simp [iter]
  | succ m ih=>
    rw [Nat.mul_succ,iter_add,ih (by omega)]
    rw [one_round F T a (h+m) _ (by omega) (by omega) hT]
    rw [Nat.mul_succ,List.replicate_add]
    rfl

theorem finish (F:Word) (T a:Nat) (out:Word) (hT:a≤T) :
    step .search (some (code spec)) F (cfg T 1 (F.length+1) a (tape T a) out)=
      cfg T 4 (F.length+1) a (tape T a) (mark out) := by
  have hw:(tape T a).getD a 0<3 := by rw [tape_read _ _ _ hT];split <;> simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) hw,wall_at]
  simp [spec,action,moveInput,moveHead,appendAction,mark]

theorem good_run (a:Nat) (tail:Word) (T:Nat)
    (hT:(List.replicate a true++false::tail).length<T) :
    let F:=List.replicate a true++false::tail
    iter (step .search (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) [])
      (a+2+(2*a+3)*tail.length+1)=
      cfg T 4 (F.length+1) a (tape T a) (mark (List.replicate (a*tail.length) true)) := by
  dsimp only
  let F:=List.replicate a true++false::tail
  have hlen:F.length=a+1+tail.length:=by simp [F];omega
  have hT':a<T:=by change F.length<T at hT;omega
  have hF:a<F.length:=by omega
  have hb:F[a]=false:=by simp [F,List.getElem_append_right]
  have hp:∀ j:Nat,j<a→F.getD j false=true:=by
    intro j hj
    have hh:j<(List.replicate a true).length:=by simpa using hj
    simp [F,List.getD_eq_getElem?_getD,List.getElem?_append_left hh,hj]
  change iter (step .search (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) []) _=cfg T 4 (F.length+1) a (tape T a) _
  rw [iter,iter_add,show a+2=(a+1)+1 by omega,iter,header_scan F T a (by omega) (by omega) hp,
    delimiter F T a hF hb hT',multiply_rounds F T a (a+2) tail.length (by omega) (by omega) hT']
  rw [show a+2+tail.length=F.length+1 by omega,finish _ _ _ _ hT'.le]

theorem unaryProduct_rep : WRep unaryProduct := by
  refine ⟨routine spec 1,fun F=>?_⟩
  let T:=(F.length+2)^2
  have hT:F.length<T:=by dsimp [T];rw [pow_two];simp only [Nat.add_mul,Nat.mul_add];omega
  unfold unaryProduct
  cases hh:RawParser.readUnaryHeader F with
  | none=>
    have hall:=PCMRight.header_none F hh
    apply routine_correct spec 1 F [] (F.length+2) (F.length+1) (F.length+1) (tape T F.length)
    · rw [show 1+1=2 by decide,pow_two];exact Nat.le_mul_self _
    · change iter _ _ (F.length+2)=_
      rw [show F.length+2=(F.length+1)+1 by omega,iter,header_scan F T F.length le_rfl hT.le hall,
        missing_delimiter F T hT]
      rfl
  | some p=>
    obtain ⟨a,tail⟩:=p
    have hF:F=List.replicate a true++false::tail:=by
      simpa [List.append_assoc] using (RawParser.readUnaryHeader_iff _ _ _).mp hh
    have hlen:F.length=a+1+tail.length:=by rw [hF];simp;omega
    have hTa:(List.replicate a true++false::tail).length<T:=by rw [←hF]; exact hT
    apply routine_correct spec 1 F (List.replicate (a*tail.length) true)
      (a+2+(2*a+3)*tail.length+1) (F.length+1) a (tape T a)
    · rw [hlen,show 1+1=2 by decide,pow_two]
      nlinarith
    · have hr:=good_run a tail T hTa
      dsimp only at hr
      rw [←hF] at hr
      exact hr

#print axioms start
#print axioms push
#print axioms delimiter
#print axioms header_scan
#print axioms missing_delimiter
#print axioms enter
#print axioms descend
#print axioms descent
#print axioms origin_turn
#print axioms ascend
#print axioms ascent
#print axioms next_input
#print axioms one_round
#print axioms multiply_rounds
#print axioms finish
#print axioms good_run
#print axioms unaryProduct_rep
end ATG.PaperII.PCMUnaryProduct
