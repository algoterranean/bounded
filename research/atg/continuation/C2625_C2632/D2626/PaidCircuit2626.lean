import FormedNonRes
namespace D2626
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare
open ATG.BinaryPVIteration ATG.BinaryPVSelect D2554.Formed D2562 D2578
noncomputable section
set_option maxHeartbeats 3000000

def paidWidth {n:Nat}(a b:Term n):Term n:=.app clockAdd ![a,b]
theorem paidWidth_exact {n:Nat}(a b:Term n)(e:Args n):
    (evalTerm (paidWidth a b) e).size=(evalTerm a e).size+(evalTerm b e).size:=by
  change (evalCode clockAdd (fun j=>evalTerm (![a,b] j) e)).size=_
  rw [eval_vec2,clockAdd_exact]

-- A literal two-parent NAND gate list. The inputs occupy slots
-- 0..|n|-1, gates append at |n|+j. Each parent field has
-- size(|n|+|g|) bits (logarithmic in the wire count).
-- Read-only input c may contain arbitrary high junk, ignored.
def wireField {n:Nat}(width c j:Term n):Term n:=fieldT width c j
def wireIndex (w c j:Nat):Nat:=(c/2^(w*j))%2^w
def wireField_exact {n:Nat}(w c j:Term n)(e:Args n):
    evalTerm (wireField w c j) e=wireIndex (evalTerm w e).size (evalTerm c e) (evalTerm j e):=by
  rw [wireField,field_exact]
  rfl

theorem chooseT_eval {n:Nat}(s a b:Term n)(e:Args n):
  evalTerm (chooseT s a b) e=if evalTerm s e=0 then evalTerm b e else evalTerm a e:=by
  unfold chooseT;rw [evalTerm,eval_vec3,choose_exact]

def nandT {n:Nat}(a b:Term n):Term n:=chooseT (mul a b) z one
theorem nandT_exact {n:Nat}(a b:Term n)(e:Args n):
    evalTerm (nandT a b) e=if evalTerm a e*evalTerm b e=0 then 1 else 0:=by
  rw [nandT,chooseT_eval]
  rfl

def addBitT {n:Nat}(w a j b:Term n):Term n:=
    lowT w (add a (mul b (sh (indexClockT w j) one)))
theorem addBitT_exact {n:Nat}(w a j b:Term n)(e:Args n):
    evalTerm (addBitT w a j b) e=
      (evalTerm a e+evalTerm b e*2^(min (evalTerm w e).size (evalTerm j e)))%2^(evalTerm w e).size:=by
  rw [addBitT,lowT_exact]
  change (evalTerm a e+evalTerm b e*2^((evalTerm (indexClockT w j) e).size*Nat.size 1))%2^(evalTerm w e).size=_
  rw [Nat.size_one,Nat.mul_one,indexClock_exact]

-- Parameters n,g,c,x. Gate rows are stored as adjacent fixed-width fields.
def gateWidth : Term 6:=paidWidth (.var 2) (.var 3)
def wireWidth : Term 6:=add (len (.var 2)) (len (.var 3))
def leftRef : Term 6:=wireField wireWidth (.var 4) (mul two (.var 1))
def rightRef : Term 6:=wireField wireWidth (.var 4) (succ (mul two (.var 1)))
def gateBit : Term 6:=nandT (bitT (.var 0) leftRef) (bitT (.var 0) rightRef)
def gateUpdate : Code 6:=.compose
  (addBitT gateWidth (.var 0) (add (len (.var 2)) (.var 1)) gateBit)
def gateSeed : Code 4:=.compose (lowT (.var 0) (.var 3))
def gateBound : Code 5:=.compose (sh (paidWidth (.var 1) (.var 2)) one)
def gateLoop : Code 5:=iterCode gateSeed gateUpdate gateBound

def nand (a l r:Nat):Nat:=if bitAt a l*bitAt a r=0 then 1 else 0
def nextGate (n g c a j:Nat):Nat:=
  let w:=n.size+g.size
  (a+nand a (wireIndex w.size c (2*j)) (wireIndex w.size c (2*j+1))*
    2^(min w (n.size+j)))%2^w

theorem update_exact (n g c x a j:Nat):
    evalCode gateUpdate (stepArgs a j ![n,g,c,x])=nextGate n g c a j:=by
  let e:Args 6:=stepArgs a j ![n,g,c,x]
  change evalTerm (addBitT gateWidth (.var 0) (add (len (.var 2)) (.var 1)) gateBit) e=_
  rw [addBitT_exact,gateBit,nandT_exact,bitT_eval,bitT_eval,leftRef,rightRef,
    wireField_exact,wireField_exact]
  have hw:(evalTerm gateWidth e).size=n.size+g.size:=paidWidth_exact _ _ _
  rw [hw]
  rfl

def gateState (n g c x:Nat)(j:Nat):Nat:=stage gateSeed gateUpdate ![n,g,c,x] j

theorem seed_exact (n g c x:Nat):gateState n g c x 0=x%2^n.size:=by
  change evalTerm (lowT (.var 0) (.var 3)) (![n,g,c,x]:Args 4)=_
  rw [lowT_exact];rfl

theorem state_succ (n g c x j:Nat):
    gateState n g c x (j+1)=nextGate n g c (gateState n g c x j) j:=update_exact _ _ _ _ _ _

theorem state_width (n g c x j:Nat):gateState n g c x j<2^(n.size+g.size):=by
  cases j with
  | zero=>
    rw [seed_exact]
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  | succ j=>rw [state_succ];exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem gateLoop_exact (n g c x:Nat):
    evalCode gateLoop (push g ![n,g,c,x])=gateState n g c x g.size:=by
  rw [gateLoop,iter_eval]
  · rfl
  · intro k
    have hb:=state_width n g c x k.size
    change gateState n g c x k.size≤evalCode gateBound (push k ![n,g,c,x])
    have he:evalCode gateBound (push k ![n,g,c,x])=2^(n.size+g.size):=by
      change 2^((evalTerm (paidWidth (.var 1) (.var 2)) (push k ![n,g,c,x])).size*Nat.size 1)=_
      rw [paidWidth_exact,Nat.size_one,Nat.mul_one];rfl
    rw [he];exact hb.le

-- Output is the last wire (default zero if no wires). A fixed Code4.
def circuitValue : Code 4:=.compose
  (chooseT (eqT (add (len (.var 0)) (len (.var 1))) z) z
    (bitT (.app gateLoop ![.var 1,.var 0,.var 1,.var 2,.var 3])
      (predT (add (len (.var 0)) (len (.var 1))))))
def output (n g c x:Nat):Nat:=
  if n.size+g.size=0 then 0 else bitAt (gateState n g c x g.size) (n.size+g.size-1)

theorem circuitValue_exact (n g c x:Nat):evalCode circuitValue ![n,g,c,x]=output n g c x:=by
  let e:Args 4:=![n,g,c,x]
  change evalTerm (chooseT (eqT (add (len (.var 0)) (len (.var 1))) z) z
    (bitT (.app gateLoop ![.var 1,.var 0,.var 1,.var 2,.var 3])
      (predT (add (len (.var 0)) (len (.var 1)))))) e=_
  rw [chooseT_eval,eqT_eval,bitT_eval]
  have he:evalTerm (.app gateLoop ![.var 1,.var 0,.var 1,.var 2,.var 3]) e=
    gateState n g c x g.size:=by
    change evalCode gateLoop (fun j=>evalTerm (![.var 1,.var 0,.var 1,.var 2,.var 3] j) e)=_
    have hv:(fun j=>evalTerm (![.var 1,.var 0,.var 1,.var 2,.var 3] j) e)=push g ![n,g,c,x]:=by
      funext j
      cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases with
          | zero=>rfl
          | succ j=>cases j using Fin.cases with
            | zero=>rfl
            | succ j=>rw [Fin.eq_zero j];rfl
    rw [hv,gateLoop_exact]
  rw [he]
  change (if (if n.size+g.size=0 then 1 else 0)=0 then
    bitAt (gateState n g c x g.size) (evalCode predCode (fun _=>n.size+g.size)) else 0)=_
  rw [pred_exact]
  unfold output
  by_cases h:n.size+g.size=0 <;> simp only [h,if_true,if_false,Nat.one_ne_zero]

#print axioms update_exact
#print axioms state_width
#print axioms gateLoop_exact
#print axioms circuitValue_exact
end
end D2626
