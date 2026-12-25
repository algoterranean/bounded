import PaperIVSeries1083ReferenceSyntaxInput
import PaperIVSeries1083GateHalf

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1080.Candidate (conj)
set_option maxHeartbeats 2000000

theorem ev_num (n : NEnv listModel) (S : SEnv listModel) (v d : Nat) : ev n S (nE v) d=v :=
  numeral_exact n S v d
theorem ev_zero (n : NEnv listModel) (S : SEnv listModel) (d : Nat) : ev n S zero d=0 := rfl
theorem ev_one (n : NEnv listModel) (S : SEnv listModel) (d : Nat) : ev n S one d=1 := rfl
theorem ev_add (n : NEnv listModel) (S : SEnv listModel) (a b : E) (d : Nat) :
  ev n S (add a b) d=ev n S a d+ev n S b d := rfl
theorem ev_mul (n : NEnv listModel) (S : SEnv listModel) (a b : E) (d : Nat) :
  ev n S (mul a b) d=ev n S a d*ev n S b d := rfl
theorem ev_succ (n : NEnv listModel) (S : SEnv listModel) (a : E) (d : Nat) :
  ev n S (succ a) d=ev n S a d+1 := rfl
theorem ev_free (n : NEnv listModel) (S : SEnv listModel) (j d : Nat) :
  ev n S (free j) d=n (d+j) := rfl

theorem ev_bound (n : NEnv listModel) (S : SEnv listModel) (d x : Nat) :
    ev (push x n) S (fun e=>.var (e-(d+1))) (d+1)=x := by
  simp [ev,evalTerm,push]

def Stable (a : E) (d : Nat) : Prop :=
  ∀ (N : NEnv listModel) (S : SEnv listModel) (e x : Nat),d≤e →
    ev (push x N) S a (e+1)=ev N S a e

theorem stable_free (j d : Nat) : Stable (free j) d := by
  intro N S e x _
  simp [ev_free,push,show e+1+j=e+j+1 by omega]

theorem stable_num (v d : Nat) : Stable (nE v) d := by
  intro N S e x he
  rw [ev_num,ev_num]

theorem stable_zero (d : Nat) : Stable zero d := by
  intro N S e x he
  rfl

theorem stable_add {a b : E} {d : Nat} (ha:Stable a d) (hb:Stable b d) : Stable (add a b) d := by
  intro N S e x he
  rw [ev_add,ev_add,ha N S e x he,hb N S e x he]

theorem stable_mul {a b : E} {d : Nat} (ha:Stable a d) (hb:Stable b d) : Stable (mul a b) d := by
  intro N S e x he
  rw [ev_mul,ev_mul,ha N S e x he,hb N S e x he]

theorem stable_from {a : E} {d : Nat} (h:Stable a d) : Stable a (d+1) :=
  fun N S e x he=>h N S e x (by omega)

theorem stable_bound (d : Nat) : Stable (fun e=>.var (e-(d+1))) (d+1) := by
  intro N S e x he
  have h : e+1-(d+1)=(e-(d+1))+1:=by omega
  simp [ev,evalTerm,push,h]

theorem ev_k (N : NEnv listModel) (S : SEnv listModel) (l : E) (d : Nat) :
    ev N S (kT l) d=6*ev N S l d+30 := by simp [kT,ev_add,ev_mul,ev_num]
theorem ev_h (N : NEnv listModel) (S : SEnv listModel) (l : E) (d : Nat) :
    ev N S (hT l) d=3*ev N S l d+10 := by simp [hT,ev_add,ev_mul,ev_num]
theorem ev_main (N : NEnv listModel) (S : SEnv listModel) (h t : E) (d : Nat) :
    ev N S (mainCountT h t) d=8+ev N S t d*(15+12*ev N S h d) := by
  simp [mainCountT,strideT,ev_add,ev_mul,ev_num]
theorem ev_stage (N : NEnv listModel) (S : SEnv listModel) (h i : E) (j d : Nat) :
    ev N S (sField h i j) d=stageAddr (ev N S h d) (ev N S i d) j := by
  simp [sField,stageT,strideT,stageAddr,ev_add,ev_mul,ev_num]
theorem ev_power (N : NEnv listModel) (S : SEnv listModel) (h i j : E) (outer : Bool) (f d : Nat) :
    ev N S (powField h i j outer f) d=powerAddr (ev N S h d) (ev N S i d) (ev N S j d) outer f := by
  cases outer <;> simp [powField,powStart,powerAddr,ev_stage,ev_add,ev_mul,ev_num,ev_zero]

theorem ev_conj_cons (N : NEnv listModel) (S : SEnv listModel) (p : P) (L : List P) (d : Nat) :
    Eval listModel N S (conj (p::L) d) ↔ Eval listModel N S (p d) ∧ Eval listModel N S (conj L d) := Iff.rfl
theorem ev_conj_nil (N : NEnv listModel) (S : SEnv listModel) (d : Nat) :
    Eval listModel N S (conj [] d) ↔ True := Iff.rfl
theorem ev_imp (N : NEnv listModel) (S : SEnv listModel) (a b : P) (d : Nat) :
    Eval listModel N S (imp a b d) ↔ (Eval listModel N S (a d)→Eval listModel N S (b d)) := Iff.rfl
theorem ev_not (N : NEnv listModel) (S : SEnv listModel) (a : P) (d : Nat) :
    Eval listModel N S (PaperI.NativeFormula.not a d) ↔ ¬Eval listModel N S (a d) := Iff.rfl
theorem ev_lt (N : NEnv listModel) (S : SEnv listModel) (a b : E) (d : Nat) :
    Eval listModel N S (lt a b d) ↔ ev N S a d<ev N S b d := by
  change (ev N S a d≤ev N S b d ∧ ¬ev N S a d=ev N S b d) ↔ _
  omega
theorem ev_eq (N : NEnv listModel) (S : SEnv listModel) (a b : E) (d : Nat) :
    Eval listModel N S (eq a b d) ↔ ev N S a d=ev N S b d := Iff.rfl
theorem ev_all (N : NEnv listModel) (S : SEnv listModel) (a : E) (p : E→P) (d : Nat) :
    Eval listModel N S (all a p d) ↔
    ∀ x≤ev N S a d,Eval listModel (push x N) S (p (fun e=>.var (e-(d+1))) (d+1)) := Iff.rfl

theorem ev_clip (N : NEnv listModel) (S : SEnv listModel) (k cap raw dst : E) (d : Nat) :
    Eval listModel N S (clipF k cap raw dst d) ↔
    clipNumeric (val (ev N S k d) (S 0) (ev N S cap d))
      (val (ev N S k d) (S 0) (ev N S raw d)) (val (ev N S k d) (S 0) (ev N S dst d)) := by
  change (Eval listModel N S (opLess k raw cap d) ∧ Eval listModel N S (opEqual k dst raw d)) ∨
    (¬ Eval listModel N S (opLess k raw cap d) ∧ Eval listModel N S (opEqual k dst cap d)) ↔ _
  rw [eval_opLess,eval_opEqual,eval_opEqual]
  rfl

theorem stage_addr_small (H T i j : Nat) (hi:i<T) (hj:j<15+12*H) :
    stageAddr H i j<8+T*(15+12*H) := by
  have hm:=Nat.mul_le_mul_right (15+12*H) (by omega : i+1≤T)
  rw [Nat.add_mul,one_mul] at hm
  unfold stageAddr;omega
theorem pow_addr_small (H T i j f : Nat) (outer : Bool) (hi:i<T) (hj:j<H) (hf:f<6) :
    powerAddr H i j outer f<8+T*(15+12*H) := by
  unfold powerAddr stageAddr
  have hm:=Nat.mul_le_mul_right (15+12*H) (by omega : i+1≤T)
  rw [Nat.add_mul,one_mul] at hm
  cases outer <;> simp <;> omega

end ATG.PaperIVSeries1084
