import Dispatcher
namespace D2586
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration D2554.Formed D2562 D2578
noncomputable section
open Classical
set_option maxHeartbeats 3000000

-- Outer state record contains seven fields (q,k,n,tag,r0,r1,r2), each
-- width 4|s|², enough for the FULL old/new occurrence DB, not digest.
def stateWidth {n:Nat}(s:Term n):Term n:=.app clockMul ![frameT s,s]
def sixtyfour {n:Nat}:Term n:=mul (mul eight eight) one
def stateFrame {n:Nat}(s:Term n):Term n:=.app clockMul ![stateWidth s,sixtyfour]

theorem stateWidth_exact {n:Nat}(s:Term n)(e:Args n):
  (evalTerm (stateWidth s) e).size=4*(evalTerm s e).size*(evalTerm s e).size:=by
  change (evalCode clockMul (fun j=>evalTerm (![frameT s,s] j) e)).size=_
  rw [eval_vec2,clockMul_exact,frame_exact]

theorem stateFrame_exact {n:Nat}(s:Term n)(e:Args n):
  (evalTerm (stateFrame s) e).size=4*(evalTerm s e).size*(evalTerm s e).size*7:=by
  change (evalCode clockMul (fun j=>evalTerm (![stateWidth s,sixtyfour] j) e)).size=_
  rw [eval_vec2,clockMul_exact,stateWidth_exact]
  have h:evalTerm (sixtyfour:Term n) e=64:=rfl
  rw [h]
  have hs:(64:Nat).size=7:=by change (2^6:Nat).size=7;rw [Nat.size_pow]
  rw [hs]

def fieldS {n:Nat}(s r j:Term n):Term n:=fieldT (stateWidth s) r j
def stateDigit (s r j:Nat):Nat:=
  (r/2^(4*s.size*s.size*j))%2^(4*s.size*s.size)
theorem fieldS_exact {n:Nat}(s r j:Term n)(e:Args n):
  evalTerm (fieldS s r j) e=stateDigit (evalTerm s e) (evalTerm r e) (evalTerm j e):=by
  rw [fieldS,field_exact,digitOf,stateWidth_exact]
  rfl

-- A prior state row is selected at exactly i-1 from the full packed
-- prefix. i=0 is not a legal transition; its initial state is checked
-- separately by the actual source initialization relation.
def prev :Term 4:=digitIndex (stateFrame (.var 3)) (.var 3) (predT (.var 0)) (.var 1)
def old (j:Term 4):Term 4:=fieldS (.var 3) prev j
def new (j:Term 4):Term 4:=fieldS (.var 3) (.var 2) j
def five {n:Nat}:Term n:=succ four
def six {n:Nat}:Term n:=succ five
def stepCode : Code 4:=.compose
  (andList [leT one (.var 0),leT (.var 0) (len (.var 3)),
    leT (succ (.var 2)) (sh (stateFrame (.var 3)) one),
    .app dispatcher ![old z,old one,old two,new z,new one,new two,new three,new four,new five,new six,.var 3]])

def outerBase (s:Nat):Nat:=2^(4*s.size*s.size*7)
def priorRow (i q s:Nat):Nat:=G2420.digit (outerBase s) q (i-1)

theorem prev_exact (i q r s:Nat)(h:i ≤ s.size):
  evalTerm prev ![i,q,r,s]=priorRow i q s:=by
  rw [prev,digitIndex_exact]
  · rw [stateFrame_exact]
    change G2420.digit (outerBase s) q (evalCode predCode (fun _=>i))=_
    rw [pred_exact];rfl
  · change evalCode predCode (fun _=>i)≤s.size
    rw [pred_exact];omega

theorem old_exact (i q r s j:Nat)(t:Term 4)(ht:evalTerm t ![i,q,r,s]=j)
    (h:i ≤ s.size):
  evalTerm (old t) ![i,q,r,s]=stateDigit s (priorRow i q s) j:=by
  rw [old,fieldS_exact,prev_exact _ _ _ _ h,ht];rfl
theorem new_exact (i q r s j:Nat)(t:Term 4)(ht:evalTerm t ![i,q,r,s]=j):
  evalTerm (new t) ![i,q,r,s]=stateDigit s r j:=by
  rw [new,fieldS_exact,ht];rfl

theorem app11_exact {n:Nat}(a b c d e f g h i j k:Term n)(v:Args n):
  (fun l=>evalTerm (![a,b,c,d,e,f,g,h,i,j,k] l) v)=
  ![evalTerm a v,evalTerm b v,evalTerm c v,evalTerm d v,evalTerm e v,evalTerm f v,
    evalTerm g v,evalTerm h v,evalTerm i v,evalTerm j v,evalTerm k v]:=by
  funext l
  cases l using Fin.cases with
  | zero=>rfl
  | succ l=>
    cases l using Fin.cases with
    | zero=>rfl
    | succ l=>
      cases l using Fin.cases with
      | zero=>rfl
      | succ l=>
        cases l using Fin.cases with
        | zero=>rfl
        | succ l=>
          cases l using Fin.cases with
          | zero=>rfl
          | succ l=>
            cases l using Fin.cases with
            | zero=>rfl
            | succ l=>
              cases l using Fin.cases with
              | zero=>rfl
              | succ l=>
                cases l using Fin.cases with
                | zero=>rfl
                | succ l=>
                  cases l using Fin.cases with
                  | zero=>rfl
                  | succ l=>
                    cases l using Fin.cases with
                    | zero=>rfl
                    | succ l=>rw [Fin.eq_zero l];rfl

theorem stepCode_exact (i q r s:Nat):
  evalCode stepCode ![i,q,r,s]=1 ↔
  1 ≤ i ∧ i ≤ s.size ∧ r < outerBase s ∧
  transitionOK (stateDigit s (priorRow i q s) 0) (stateDigit s (priorRow i q s) 1)
    (stateDigit s (priorRow i q s) 2)
    (stateDigit s r 0) (stateDigit s r 1) (stateDigit s r 2)
    (stateDigit s r 3) (stateDigit s r 4) (stateDigit s r 5) (stateDigit s r 6) s :=by
  let e:Args 4:=![i,q,r,s]
  change evalTerm (andList [leT one (.var 0),leT (.var 0) (len (.var 3)),
    leT (succ (.var 2)) (sh (stateFrame (.var 3)) one),
    .app dispatcher ![old z,old one,old two,new z,new one,new two,new three,new four,new five,new six,.var 3]]) e=1 ↔ _
  rw [andList_exact]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,leT_eval]
  have hf:=stateFrame_exact (.var 3) e
  change ((evalTerm (stateFrame (.var 3)) e).size)=4*s.size*s.size*7 at hf
  change ((if 1 ≤ i then 1 else 0)=1 ∧ (if i ≤ s.size then 1 else 0)=1 ∧
    (if r+1 ≤ 2^((evalTerm (stateFrame (.var 3)) e).size*Nat.size 1) then 1 else 0)=1 ∧
      evalCode dispatcher (fun j=>evalTerm (![old z,old one,old two,new z,new one,new two,new three,new four,new five,new six,.var 3] j) e)=1) ↔ _
  rw [hf,Nat.size_one,Nat.mul_one]
  by_cases hi:i ≤ s.size
  · rw [app11_exact]
    have h0:evalTerm (old z) e=stateDigit s (priorRow i q s) 0:=old_exact _ _ _ _ _ _ rfl hi
    have h1:evalTerm (old one) e=stateDigit s (priorRow i q s) 1:=old_exact _ _ _ _ _ _ rfl hi
    have h2:evalTerm (old two) e=stateDigit s (priorRow i q s) 2:=old_exact _ _ _ _ _ _ rfl hi
    have h3:evalTerm (new z) e=stateDigit s r 0:=new_exact _ _ _ _ _ _ rfl
    have h4:evalTerm (new one) e=stateDigit s r 1:=new_exact _ _ _ _ _ _ rfl
    have h5:evalTerm (new two) e=stateDigit s r 2:=new_exact _ _ _ _ _ _ rfl
    have h6:evalTerm (new three) e=stateDigit s r 3:=new_exact _ _ _ _ _ _ rfl
    have h7:evalTerm (new four) e=stateDigit s r 4:=new_exact _ _ _ _ _ _ rfl
    have h8:evalTerm (new five) e=stateDigit s r 5:=new_exact _ _ _ _ _ _ rfl
    have h9:evalTerm (new six) e=stateDigit s r 6:=new_exact _ _ _ _ _ _ rfl
    rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
    change ((if 1 ≤ i then 1 else 0)=1 ∧ (if i ≤ s.size then 1 else 0)=1 ∧
      (if r+1 ≤ outerBase s then 1 else 0)=1 ∧
      evalCode dispatcher (env (stateDigit s (priorRow i q s) 0) (stateDigit s (priorRow i q s) 1)
        (stateDigit s (priorRow i q s) 2)
        (stateDigit s r 0) (stateDigit s r 1) (stateDigit s r 2)
        (stateDigit s r 3) (stateDigit s r 4) (stateDigit s r 5) (stateDigit s r 6) s)=1) ↔ _
    rw [dispatcher_exact]
    simp [hi,Nat.succ_le_iff]
  · simp [hi]

-- Full-chain entry adapter receives the exact initialized state row
-- as a separate parameter. At index zero require literal equality, not
-- a free state guessed by the proof. SourceInitial_exact fixes its
-- standard source semantics; the raw->initial formed producer is not
-- part of this checker.
def initializedStep : Code 5:=.compose
  (chooseT (eqT (.var 0) z)
    (andList [eqT (.var 2) (.var 4),
      leT (succ (.var 2)) (sh (stateFrame (.var 3)) one)])
    (.app stepCode ![.var 0,.var 1,.var 2,.var 3]))

theorem initializedStep_exact (i q r s init:Nat):
  evalCode initializedStep ![i,q,r,s,init]=1 ↔
    if i=0 then r=init ∧ r < outerBase s else evalCode stepCode ![i,q,r,s]=1 :=by
  let e:Args 5:=![i,q,r,s,init]
  change evalTerm (chooseT (eqT (.var 0) z)
    (andList [eqT (.var 2) (.var 4),
      leT (succ (.var 2)) (sh (stateFrame (.var 3)) one)])
    (.app stepCode ![.var 0,.var 1,.var 2,.var 3])) e=1 ↔ _
  rw [chooseT_eval,eqT_eval]
  change (if (if i=0 then 1 else 0)=0 then
    evalCode stepCode (fun j=>evalTerm (![.var 0,.var 1,.var 2,.var 3] j) e)
    else evalTerm (andList [eqT (.var 2) (.var 4),
      leT (succ (.var 2)) (sh (stateFrame (.var 3)) one)]) e)=1 ↔ _
  by_cases h:i=0
  · simp only [h,if_true,Nat.one_ne_zero,if_false]
    rw [andList_exact]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,eqT_eval,leT_eval]
    have hf:=stateFrame_exact (.var 3) e
    change ((evalTerm (stateFrame (.var 3)) e).size)=4*s.size*s.size*7 at hf
    change ((if r=init then 1 else 0)=1 ∧
      (if r+1 ≤ 2^((evalTerm (stateFrame (.var 3)) e).size*Nat.size 1) then 1 else 0)=1) ↔ _
    rw [hf,Nat.size_one,Nat.mul_one]
    simp [outerBase,Nat.succ_le_iff]
  · simp only [h,if_false,if_true]
    rw [eval4]
    rfl

def stateRadix (s:Nat):Nat:=2^(4*s.size*s.size)
def encodeState (s q k n t r u v:Nat):Nat:=
  D2570.pack (stateRadix s) [q,k,n,t,r,u,v]

theorem state_encode_exact (s q k n t r u v:Nat)
    (H:∀ a∈[q,k,n,t,r,u,v],a < stateRadix s):
    encodeState s q k n t r u v < outerBase s ∧
    (∀ (i a:Nat),([q,k,n,t,r,u,v]:List Nat)[i]?=some a →
      stateDigit s (encodeState s q k n t r u v) i=a) :=by
  have hb:outerBase s=(stateRadix s)^7:=by unfold outerBase stateRadix;rw [Nat.pow_mul]
  have he (a i:Nat):stateDigit s a i=D2570.digit (stateRadix s) a i:=by
    unfold stateDigit D2570.digit stateRadix;rw [Nat.pow_mul]
  refine ⟨?_,?_⟩
  · rw [hb,encodeState]
    exact D2570.pack_bound (Nat.pow_pos (by decide)) H
  · intro i a ha
    rw [he,encodeState]
    exact D2570.pack_digit ha H

theorem initialized_state_row (s q k n:Nat)(H:∀ a∈[q,k,n,0,0,0,0],a < stateRadix s):
    let init:=encodeState s q k n 0 0 0 0
    evalCode initializedStep ![0,0,init,s,init]=1 ∧
    stateDigit s init 0=q ∧ stateDigit s init 1=k ∧ stateDigit s init 2=n:=by
  extract_lets init
  obtain ⟨hb,hd⟩:=state_encode_exact s q k n 0 0 0 0 H
  refine ⟨?_,hd 0 _ rfl,hd 1 _ rfl,hd 2 _ rfl⟩
  rw [initializedStep_exact]
  simp;exact hb

#print axioms state_encode_exact
#print axioms initialized_state_row
#print axioms initializedStep_exact
#print axioms stateWidth_exact
#print axioms stateFrame_exact
#print axioms prev_exact
#print axioms stepCode_exact
end
end D2586
