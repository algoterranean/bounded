import Mathlib.Tactic.Ring
import BinaryPVGrammarBits
import BinaryPVIteration
import BinaryPVCompare
namespace D2698
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVGrammarBits ATG.BinaryPVIteration ATG.BinaryPVCompare ATG.BinaryPVSelect
noncomputable section
set_option maxHeartbeats 2000000
-- Same literal low-bit formed recursion as historic NativeVerifier2430.
def lowStep : Code 3 :=
  .compose (add (.var 0)
    (mul (.app bitCode ![.var 2, len (.var 1)]) (sh (.var 1) one)))
def lowCode : Code 2 :=
  .notation (.compose z) lowStep lowStep (.compose (sh (.var 0) one))

theorem mod_double (a k : Nat) :
    a % 2^(k+1) = a % 2^k + a / 2^k % 2 * 2^k := by
  rw [pow_succ]
  have h := Nat.mod_add_div (a % (2^k*2)) (2^k)
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
  rw [Nat.mul_comm (2^k)] at h
  exact h.symm

theorem lowStep_exact (r u a : Nat) :
  evalCode lowStep (push r (push u (fun _=>a))) =
  r + a / 2^u.size % 2 * 2^u.size := by
  change r + evalCode bitCode ![a,u.size] * 2^(u.size * Nat.size 1) = _
  rw [bitCode_exact, Nat.size_one, Nat.mul_one]
  rfl

theorem lowCode_exact (c a : Nat) :
  evalCode lowCode (push c (fun _=>a)) = a % 2^c.size := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hc:c=0
    · subst c
      change recValue _ _ _ _ (tail (push 0 (fun _=>a))) 0 = _
      rw [push_tail, recValue_zero]
      · simp [evalCode,evalTerm,z,Nat.size_zero,Nat.mod_one]
      · exact Nat.zero_le _
    · have hsize:c.size=(c/2).size+1 := by simpa [msp] using size_half c hc
      have hh:=ih (c/2) (by omega)
      change recValue _ _ _ _ (tail (push c (fun _=>a))) c=_
      rw [push_tail,recValue,dif_neg hc]
      have he:recValue (evalCode (.compose z)) (evalCode lowStep) (evalCode lowStep)
        (evalCode (.compose (sh (.var 0) one))) (fun _=>a) (c/2)=a % 2^(c/2).size := by
        simpa only [lowCode,evalCode,push_zero,push_tail] using hh
      simp only [he,ite_self]
      rw [lowStep_exact, ←mod_double, ←hsize]
      apply capValue_eq
      change a % 2^c.size ≤ 2^(c.size*Nat.size 1)
      rw [Nat.size_one,Nat.mul_one]
      exact (Nat.mod_lt _ (Nat.pow_pos (by decide))).le

def lowT {n:Nat}(c w:Term n):Term n:=.app lowCode ![c,w]

theorem lowT_exact {n:Nat}(c w:Term n)(x:Args n):
    evalTerm (lowT c w) x=evalTerm w x % 2^(evalTerm c x).size := by
  unfold lowT
  rw [evalTerm,eval_vec2]
  have he:(![evalTerm c x,evalTerm w x]:Args 2)=push (evalTerm c x) (fun _=>evalTerm w x) := by
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>rw [Fin.eq_zero j];rfl
  rw [he,lowCode_exact]



def two {n}:Term n:=succ one
def clock2 {n}(c:Term n):Term n:=.app clockAdd ![c,c]
theorem clock2_exact {n}(c:Term n)(x:Args n):
    (evalTerm (clock2 c) x).size=2*(evalTerm c x).size:=by
  unfold clock2
  rw [evalTerm,eval_vec2,clockAdd_exact]
  omega

def wT:Term 3:=clock2 (.var 2)
def aT:Term 3:=lowT wT (.var 0)
def pT:Term 3:=lowT wT (ms (.var 0) (len wT))
def oT:Term 3:=ms (ms (.var 0) (len wT)) (len wT)
def aNext (b:Bool):Term 3:=if b then aT else succ aT
def pNext (b:Bool):Term 3:=if b then add pT aT else pT
def emitT (b:Bool):Term 3:=leT (mul (aNext b) (succ (len (.var 1))))
  (add (mul two (pNext b)) (mul (aNext b) (aNext b)))
def step (b:Bool):Code 3:=.compose
  (add (mul (sh wT one)
    (add (mul (sh wT one) (add (mul two oT) (emitT b))) (pNext b))) (aNext b))
def seed:Code 1:=.compose z
def cap:Code 2:=.compose
  (mul (sh (clock2 (.var 1)) one) (mul (sh (clock2 (.var 1)) one) (sh (.var 0) one)))
def loop:Code 2:=.notation seed (step false) (step true) cap
def orderCode:Code 1:=.compose
  (ms (ms (.app loop ![.var 0,.var 0]) (len (clock2 (.var 0)))) (len (clock2 (.var 0))))

def base (c:Nat):Nat:=2^(2*c.size)
def a (c s:Nat):Nat:=s%base c
def p (c s:Nat):Nat:=s/base c%base c
def out (c s:Nat):Nat:=s/base c/base c
def an (c s:Nat)(b:Bool):Nat:=if b then a c s else a c s+1
def pn (c s:Nat)(b:Bool):Nat:=if b then p c s+a c s else p c s
def emit (c s u:Nat)(b:Bool):Nat:=
  if an c s b*(u.size+1)≤2*pn c s b+an c s b*an c s b then 1 else 0



theorem w_exact (c s u:Nat):(evalTerm wT (push s (push u (fun _ :Fin 1=>c)))).size=2*c.size:=by
  unfold wT;rw [clock2_exact];rfl

theorem a_exact (c s u:Nat):evalTerm aT (push s (push u (fun _ :Fin 1=>c)))=a c s:=by
  rw [aT,lowT_exact,w_exact];rfl

theorem p_exact (c s u:Nat):evalTerm pT (push s (push u (fun _ :Fin 1=>c)))=p c s:=by
  rw [pT,lowT_exact,w_exact]
  change s/2^((evalTerm wT (push s (push u (fun _ :Fin 1=>c)))).size)%2^(2*c.size)=_
  rw [w_exact];rfl

theorem out_exact (c s u:Nat):evalTerm oT (push s (push u (fun _ :Fin 1=>c)))=out c s:=by
  change s/2^((evalTerm wT (push s (push u (fun _ :Fin 1=>c)))).size)/2^((evalTerm wT (push s (push u (fun _ :Fin 1=>c)))).size)=_
  rw [w_exact];rfl

theorem an_exact (c s u:Nat)(b:Bool):evalTerm (aNext b) (push s (push u (fun _ :Fin 1=>c)))=an c s b:=by
  cases b
  · change evalTerm aT (push s (push u (fun _ :Fin 1=>c)))+1=_
    rw [a_exact];rfl
  · exact a_exact c s u

theorem pn_exact (c s u:Nat)(b:Bool):evalTerm (pNext b) (push s (push u (fun _ :Fin 1=>c)))=pn c s b:=by
  cases b
  · exact p_exact c s u
  · change evalTerm pT (push s (push u (fun _ :Fin 1=>c)))+evalTerm aT (push s (push u (fun _ :Fin 1=>c)))=_
    rw [p_exact,a_exact];rfl

theorem emit_exact (c s u:Nat)(b:Bool):evalTerm (emitT b) (push s (push u (fun _ :Fin 1=>c)))=emit c s u b:=by
  unfold emitT leT
  rw [evalTerm,eval_vec2,le_exact]
  change (if evalTerm (aNext b) (push s (push u (fun _ :Fin 1=>c)))*(u.size+1)≤
    2*evalTerm (pNext b) (push s (push u (fun _ :Fin 1=>c)))+evalTerm (aNext b) (push s (push u (fun _ :Fin 1=>c)))*evalTerm (aNext b) (push s (push u (fun _ :Fin 1=>c)))
    then 1 else 0)=_
  rw [an_exact,pn_exact]
  rfl

theorem step_exact (c s u:Nat)(b:Bool):evalCode (step b) (push s (push u (fun _ :Fin 1=>c)))=
    base c*(base c*(2*out c s+emit c s u b)+pn c s b)+an c s b:=by
  change 2^((evalTerm wT (push s (push u (fun _ :Fin 1=>c)))).size*Nat.size 1)*
    (2^((evalTerm wT (push s (push u (fun _ :Fin 1=>c)))).size*Nat.size 1)*
      (2*evalTerm oT (push s (push u (fun _ :Fin 1=>c)))+evalTerm (emitT b) (push s (push u (fun _ :Fin 1=>c))))+
      evalTerm (pNext b) (push s (push u (fun _ :Fin 1=>c))))+evalTerm (aNext b) (push s (push u (fun _ :Fin 1=>c)))=_
  rw [Nat.size_one,Nat.mul_one,w_exact,out_exact,emit_exact,pn_exact,an_exact]
  rfl

def acc (c y:Nat):Nat :=
  if h:y=0 then 0 else
    let u:=y/2;let s:=acc c u;let b:=decide (y%2=1)
    base c*(base c*(2*out c s+emit c s u b)+pn c s b)+an c s b
termination_by y
decreasing_by omega

theorem pack_div (B o p a:Nat)(hB:0<B)(ha:a<B):
    (B*(B*o+p)+a)/B=B*o+p:=by
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt ha,Nat.zero_add]

theorem pack_low (B o p a:Nat)(ha:a<B):
    (B*(B*o+p)+a)%B=a:=by
  rw [Nat.mul_comm B,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt ha]

theorem state_bounds (c:Nat):c.size*c.size<base c ∧ c.size<base c:=by
  unfold base
  have h:c.size<2^c.size:=Nat.lt_two_pow_self
  have hp:0<2^c.size:=Nat.two_pow_pos _
  rw [Nat.mul_comm 2,pow_mul,pow_two]
  constructor
  · exact Nat.mul_lt_mul_of_lt_of_le h h.le hp
  · have hm:=Nat.le_mul_of_pos_right (2^c.size) hp
    exact h.trans_le hm

theorem acc_bounds (c y:Nat)(hy:y≤c):
    acc c y<base c*(base c*2^y.size) ∧ a c (acc c y)≤y.size ∧ p c (acc c y)≤y.size*y.size:=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    rw [acc]
    split
    · rename_i h;subst y
      simp [a,p,base,Nat.size_zero,Nat.two_pow_pos]
    · rename_i h
      dsimp only
      let u:=y/2;let s:=acc c u;let b:=decide (y%2=1)
      let B:=base c
      have hB:0<B:=Nat.two_pow_pos _
      have hs:y.size=u.size+1:=by simpa [u,msp] using size_half y h
      have hi:=ih u (by dsimp [u];omega) (by dsimp [u];omega)
      have ha:an c s b≤y.size:=by
        have hh: a c s≤u.size:=hi.2.1
        unfold an;split<;>omega
      have hp:pn c s b≤y.size*y.size:=by
        have hh:p c s≤u.size*u.size:=hi.2.2
        have haa:a c s≤u.size:=hi.2.1
        have hmul:y.size*y.size=u.size*u.size+2*u.size+1:=by rw [hs];ring
        unfold pn;split<;>omega
      have hyc:y.size≤c.size:=Nat.size_le_size hy
      have haB:an c s b<B:=Nat.lt_of_le_of_lt (ha.trans hyc) (state_bounds c).2
      have hpB:pn c s b<B:=Nat.lt_of_le_of_lt (hp.trans (Nat.mul_le_mul hyc hyc)) (state_bounds c).1
      have hout:out c s<2^u.size:=by
        unfold out
        apply (Nat.div_lt_iff_lt_mul hB).2
        apply (Nat.div_lt_iff_lt_mul hB).2
        rw [Nat.mul_comm (2^u.size) B]
        rw [Nat.mul_comm (B*2^u.size) B]
        exact hi.1
      have he:emit c s u b≤1:=by unfold emit;split<;>omega
      have ho:2*out c s+emit c s u b<2^y.size:=by rw [hs,pow_succ];omega
      change B*(B*(2*out c s+emit c s u b)+pn c s b)+an c s b<B*(B*2^y.size) ∧
        a c (B*(B*(2*out c s+emit c s u b)+pn c s b)+an c s b)≤y.size ∧
        p c (B*(B*(2*out c s+emit c s u b)+pn c s b)+an c s b)≤y.size*y.size
      constructor
      · have hm:=Nat.mul_le_mul_left B (show 2*out c s+emit c s u b+1≤2^y.size by omega)
        rw [Nat.mul_add,Nat.mul_one] at hm
        have hm2:=Nat.mul_le_mul_left B (show B*(2*out c s+emit c s u b)+pn c s b+1≤B*2^y.size by omega)
        rw [Nat.mul_add,Nat.mul_one] at hm2
        omega
      · constructor
        · change (B*(B*(2*out c s+emit c s u b)+pn c s b)+an c s b)%B≤_
          rw [pack_low _ _ _ _ haB];exact ha
        · change (B*(B*(2*out c s+emit c s u b)+pn c s b)+an c s b)/B%B≤_
          rw [pack_div _ _ _ _ hB haB,Nat.mul_comm B,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hpB]
          exact hp

theorem loop_exact (c y:Nat)(hy:y≤c):
    evalCode loop (push y (fun _=>c))=acc c y:=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    change recValue (evalCode seed) (evalCode (step false)) (evalCode (step true)) (evalCode cap) (fun _=>c) y=_
    rw [recValue,acc]
    split
    · rename_i h;subst y
      change capValue 0 _=0
      exact capValue_eq (Nat.zero_le _)
    · rename_i h
      have hh:=ih (y/2) (by omega) (by omega)
      change recValue (evalCode seed) (evalCode (step false)) (evalCode (step true)) (evalCode cap) (fun _=>c) (y/2)=_ at hh
      dsimp only
      rw [hh]
      have hb:acc c y≤base c*(base c*2^y.size):=(acc_bounds c y hy).1.le
      rw [acc,dif_neg h] at hb
      dsimp only at hb
      by_cases he:y%2=0
      · simp only [he,if_true] at hb ⊢
        rw [step_exact]
        apply capValue_eq
        change _≤2^((evalTerm (clock2 (.var 1)) (push y (fun _=>c))).size*Nat.size 1)*
          (2^((evalTerm (clock2 (.var 1)) (push y (fun _=>c))).size*Nat.size 1)*2^(y.size*Nat.size 1))
        rw [clock2_exact,Nat.size_one,Nat.mul_one,Nat.mul_one]
        exact hb
      · have he1:y%2=1:=by omega
        simp only [he1,Nat.one_ne_zero,if_false,decide_true] at hb ⊢
        rw [step_exact]
        apply capValue_eq
        change _≤2^((evalTerm (clock2 (.var 1)) (push y (fun _=>c))).size*Nat.size 1)*
          (2^((evalTerm (clock2 (.var 1)) (push y (fun _=>c))).size*Nat.size 1)*2^(y.size*Nat.size 1))
        rw [clock2_exact,Nat.size_one,Nat.mul_one,Nat.mul_one]
        exact hb

theorem orderCode_exact (c:Nat):evalCode orderCode (fun _=>c)=out c (acc c c):=by
  change evalTerm (.app loop ![.var 0,.var 0]) (fun _=>c)/2^((evalTerm (clock2 (.var 0)) (fun _ :Fin 1=>c)).size)/2^((evalTerm (clock2 (.var 0)) (fun _ :Fin 1=>c)).size)=_
  rw [clock2_exact]
  change evalCode loop (fun j=>evalTerm ((![.var 0,.var 0]:Fin 2→Term 1) j) (fun _=>c))/2^(2*c.size)/2^(2*c.size)=_
  rw [eval_vec2]
  change evalCode loop ![c,c]/2^(2*c.size)/2^(2*c.size)=_
  have he:(![c,c]:Args 2)=push c (fun _=>c):=by
    funext j;cases j using Fin.cases
    ·rfl
    ·rename_i j;rw [Fin.eq_zero j];rfl
  rw [he,loop_exact c c (Nat.le_refl _)]
  rfl

-- Exact two-clock OR composition on the common physical field width.
def orBitT :Term 4:=chooseT (bitT (.var 2) (len (.var 1))) one
    (bitT (.var 3) (len (.var 1)))
def orStep :Code 4:=.compose (add (.var 0) (mul (sh (.var 1) one) orBitT))
def orSeed:Code 2:=.compose z
def orCap:Code 3:=.compose (sh (.var 0) one)
def orLoop:Code 3:=.notation orSeed orStep orStep orCap

def orBit (a b j:Nat):Nat:=if a/2^j%2=0 then b/2^j%2 else 1
def orAcc (a b:Nat):Nat→Nat
  | 0=>0
  | j+1=>orAcc a b j+2^j*orBit a b j

theorem orBit_exact (a b s u:Nat):
    evalTerm orBitT (push s (push u ![a,b]))=orBit a b u.size:=by
  unfold orBitT chooseT
  rw [evalTerm,eval_vec3,choose_exact]
  have ha:evalTerm (bitT (.var 2) (len (.var 1))) (push s (push u ![a,b]))=a/2^u.size%2:=bitCode_exact a u.size
  have hb:evalTerm (bitT (.var 3) (len (.var 1))) (push s (push u ![a,b]))=b/2^u.size%2:=bitCode_exact b u.size
  rw [ha,hb]
  rfl

theorem orStep_exact (a b s u:Nat):
    evalCode orStep (push s (push u ![a,b]))=s+2^u.size*orBit a b u.size:=by
  change s+2^(u.size*Nat.size 1)*evalTerm orBitT (push s (push u ![a,b]))=_
  rw [Nat.size_one,Nat.mul_one,orBit_exact]

theorem orAcc_bound (a b n:Nat):orAcc a b n<2^n:=by
  induction n with
  | zero=>simp [orAcc]
  | succ j ih=>
    rw [orAcc,pow_succ]
    have hb:orBit a b j≤1:=by unfold orBit;split<;>omega
    have hm:=Nat.mul_le_mul_left (2^j) hb
    rw [Nat.mul_one] at hm
    omega

theorem orLoop_exact (g a b:Nat):
    evalCode orLoop (push g ![a,b])=orAcc a b g.size:=by
  induction g using Nat.strong_induction_on with
  | h g ih=>
    change recValue (evalCode orSeed) (evalCode orStep) (evalCode orStep) (evalCode orCap) ![a,b] g=_
    rw [recValue]
    split
    · rename_i hg;subst g
      rw [Nat.size_zero]
      change capValue 0 _=0
      exact capValue_eq (Nat.zero_le _)
    · rename_i hg
      have hh:=ih (g/2) (by omega)
      change recValue (evalCode orSeed) (evalCode orStep) (evalCode orStep) (evalCode orCap) ![a,b] (g/2)=_ at hh
      dsimp only
      rw [hh,ite_self,orStep_exact]
      have hs:g.size=(g/2).size+1:=by simpa [msp] using size_half g hg
      rw [hs]
      change capValue (orAcc a b ((g/2).size+1)) (2^(g.size*Nat.size 1))=_
      rw [Nat.size_one,Nat.mul_one,hs]
      exact capValue_eq (orAcc_bound _ _ _).le

def parentWidthNum :Term 5:=add (len (.var 1)) (len (.var 2))
def singleFieldClock :Term 5:=.app clockMul ![parentWidthNum,.var 2]
def fullClock :Term 5:=.app clockAdd ![singleFieldClock,singleFieldClock]
def multiOrderSource :Code 5:=.compose (.app orderCode (fun _=>.app orLoop ![fullClock,.var 3,.var 4]))

theorem fullClock_length (t n g a b:Nat):
    (evalTerm fullClock ![t,n,g,a,b]).size=2*(n.size+g.size).size*g.size:=by
  unfold fullClock
  rw [evalTerm,eval_vec2,clockAdd_exact]
  have he:(evalTerm singleFieldClock ![t,n,g,a,b]).size=(n.size+g.size).size*g.size:=by
    unfold singleFieldClock
    rw [evalTerm,eval_vec2,clockMul_exact]
    rfl
  rw [he,Nat.mul_assoc]
  omega

theorem multiOrderSource_exact (t n g a b:Nat):
    evalCode multiOrderSource ![t,n,g,a,b]=
      out (orAcc a b (2*(n.size+g.size).size*g.size)) (acc (orAcc a b (2*(n.size+g.size).size*g.size)) (orAcc a b (2*(n.size+g.size).size*g.size))):=by
  change evalCode orderCode (fun _=>evalTerm (.app orLoop ![fullClock,.var 3,.var 4]) ![t,n,g,a,b])=_
  rw [orderCode_exact]
  have ho:evalTerm (.app orLoop ![fullClock,.var 3,.var 4]) ![t,n,g,a,b]=orAcc a b (2*(n.size+g.size).size*g.size):=by
    rw [evalTerm,eval_vec3]
    change evalCode orLoop ![evalTerm fullClock ![t,n,g,a,b],a,b]=_
    have he:(![evalTerm fullClock ![t,n,g,a,b],a,b]:Args 3)=push (evalTerm fullClock ![t,n,g,a,b]) ![a,b]:=by
      funext j;cases j using Fin.cases <;>rfl
    rw [he,orLoop_exact,fullClock_length]
  rw [ho]

theorem output_bound (c:Nat):out c (acc c c)<2^c.size:=by
  have hB:0<base c:=Nat.two_pow_pos _
  unfold out
  apply (Nat.div_lt_iff_lt_mul hB).2
  apply (Nat.div_lt_iff_lt_mul hB).2
  rw [Nat.mul_comm (2^c.size) (base c),Nat.mul_comm (base c*2^c.size) (base c)]
  exact (acc_bounds c c (Nat.le_refl _)).1

theorem multiOrderSource_paid (t n g a b:Nat)
    (h:2*(n.size+g.size).size*g.size≤t.size):
    evalCode multiOrderSource ![t,n,g,a,b]<2^t.size:=by
  rw [multiOrderSource_exact]
  let H:=2*(n.size+g.size).size*g.size
  have hs:(orAcc a b H).size≤H:=Nat.size_le.mpr (orAcc_bound a b H)
  exact (output_bound _).trans_le (Nat.pow_le_pow_right (by decide) (hs.trans h))

#print axioms output_bound
#print axioms multiOrderSource_paid
#print axioms orLoop_exact
#print axioms fullClock_length
#print axioms multiOrderSource_exact
#print axioms step_exact
#print axioms pack_div
#print axioms pack_low
#print axioms state_bounds
#print axioms acc_bounds
#print axioms loop_exact
#print axioms orderCode_exact
end
end D2698
