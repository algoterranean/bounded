import FormedToken
namespace D2594
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare
open ATG.BinaryPVGrammarBits ATG.BinaryPVIteration ATG.BinaryPVSelect
open D2554.Formed D2562 D2586
noncomputable section
set_option maxHeartbeats 3000000

def stateField {n:Nat}(s p j:Term n):Term n:=fieldT (widthT s) p j
def allFields (s:Nat)(st:TState):Prop:=
  ∀ x∈[st.mode,st.name,st.sign,st.clause,st.maximum,st.count,st.db],x < radix s

theorem stateField_exact {n:Nat}(s p j:Term n)(e:Args n):
    evalTerm (stateField s p j) e=D2570.digit (radix (evalTerm s e)) (evalTerm p e) (evalTerm j e):=by
  rw [stateField,field_exact,digitOf,D2570.digit]
  have he:(evalTerm (widthT s) e).size=4*(evalTerm s e).size*(evalTerm s e).size:=by
    change (evalCode clockMul (fun j=>evalTerm (![frameT s,s] j) e)).size=_
    rw [eval_vec2,clockMul_exact,frame_exact]
  rw [he,radix,Nat.pow_mul]

def packedToken : Code 3:=.compose (.app tokenCode ![
  stateField (.var 2) (.var 0) z,
  stateField (.var 2) (.var 0) one,
  stateField (.var 2) (.var 0) two,
  stateField (.var 2) (.var 0) three,
  stateField (.var 2) (.var 0) fourT,
  stateField (.var 2) (.var 0) fiveT,
  stateField (.var 2) (.var 0) (succ fiveT),.var 1,.var 2])

theorem eval9 {n:Nat}(a b c d e f g h i:Term n)(v:Args n):
 (fun j=>evalTerm (![a,b,c,d,e,f,g,h,i] j) v)=
 ![evalTerm a v,evalTerm b v,evalTerm c v,evalTerm d v,evalTerm e v,evalTerm f v,
   evalTerm g v,evalTerm h v,evalTerm i v]:=by
  funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      cases j using Fin.cases with
      | zero=>rfl
      | succ j=>
        cases j using Fin.cases with
        | zero=>rfl
        | succ j=>
          cases j using Fin.cases with
          | zero=>rfl
          | succ j=>
            cases j using Fin.cases with
            | zero=>rfl
            | succ j=>
              cases j using Fin.cases with
              | zero=>rfl
              | succ j=>
                cases j using Fin.cases with
                | zero=>rfl
                | succ j=>rw [Fin.eq_zero j];rfl

theorem packedToken_exact (s t:Nat)(st:TState)(H:allFields s st)
    (hk:st.count≤s.size)(hj:2*st.name+st.sign≤s.size):
  evalCode packedToken ![encode s st,t,s]=encode s (tokenStep (B s) st t):=by
  let e:Args 3:=![encode s st,t,s]
  have he (j:Term 3)(i x:Nat)(h:evalTerm j e=i)
      (hx:([st.mode,st.name,st.sign,st.clause,st.maximum,st.count,st.db]:List Nat)[i]?=some x):
      evalTerm (stateField (.var 2) (.var 0) j) e=x:=by
    rw [stateField_exact,h]
    change D2570.digit (radix s) (encode s st) i=x
    exact D2570.pack_digit hx H
  have h0:=he z 0 st.mode rfl rfl
  have h1:=he one 1 st.name rfl rfl
  have h2:=he two 2 st.sign rfl rfl
  have h3:=he three 3 st.clause rfl rfl
  have h4:=he fourT 4 st.maximum rfl rfl
  have h5:=he fiveT 5 st.count rfl rfl
  have h6:=he (succ fiveT) 6 st.db rfl rfl
  change evalCode tokenCode (fun j=>evalTerm (![
    stateField (.var 2) (.var 0) z,stateField (.var 2) (.var 0) one,
    stateField (.var 2) (.var 0) two,stateField (.var 2) (.var 0) three,
    stateField (.var 2) (.var 0) fourT,stateField (.var 2) (.var 0) fiveT,
    stateField (.var 2) (.var 0) (succ fiveT),.var 1,.var 2] j) e)=_
  rw [eval9,h0,h1,h2,h3,h4,h5,h6]
  exact tokenCode_exact st t s hk hj

-- Actual read of three little-endian source bits, matching R2537's
-- convention (first bit has token weight four, third weight one).
def wordToken (x j:Nat):Nat:=4*bitAt x (3*j)+2*bitAt x (3*j+1)+bitAt x (3*j+2)
def wordTokenT {n:Nat}(x j:Term n):Term n:=
  add (add (mul fourT (bitT x (mul three j)))
    (mul two (bitT x (succ (mul three j)))))
    (bitT x (add (mul three j) two))

theorem wordTokenT_exact {n:Nat}(x j:Term n)(e:Args n):
  evalTerm (wordTokenT x j) e=wordToken (evalTerm x e) (evalTerm j e):=by
  change 4*evalTerm (bitT x (mul three j)) e+2*evalTerm (bitT x (succ (mul three j))) e+
    evalTerm (bitT x (add (mul three j) two)) e=_
  rw [D2578.bitT_eval,D2578.bitT_eval,D2578.bitT_eval]
  rfl

def parserStep : Code 4:=.compose (.app packedToken ![.var 0,wordTokenT (.var 2) (.var 1),.var 3])

theorem parserStep_exact (x s j:Nat)(st:TState)(H:allFields s st)
    (hk:st.count≤s.size)(hj:2*st.name+st.sign≤s.size):
  evalCode parserStep (stepArgs (encode s st) j ![x,s])=
    encode s (tokenStep (B s) st (wordToken x j)):=by
  let e:=stepArgs (encode s st) j ![x,s]
  change evalCode packedToken (fun i=>evalTerm (![.var 0,wordTokenT (.var 2) (.var 1),.var 3] i) e)=_
  rw [eval_vec3,wordTokenT_exact]
  exact packedToken_exact _ _ _ H hk hj

-- A paid internal loop of explicit length |clock|. The accepted token
-- count is supplied by the caller; validation of the marker and full
-- token count against the raw word is a separate check.
def stateCap {n:Nat}(s:Term n):Term n:=
  sh (.app clockMul ![widthT s,mul eight eight]) one
def parserLoop:Code 3:=iterCode (.compose z) parserStep (.compose (stateCap (.var 2)))

theorem stateCap_exact {n:Nat}(s:Term n)(e:Args n):
  evalTerm (stateCap s) e=(radix (evalTerm s e))^7:=by
  change 2^((evalTerm (.app clockMul ![widthT s,mul eight eight]) e).size*Nat.size 1)=_
  have he:(evalTerm (.app clockMul ![widthT s,mul eight eight]) e).size=
      4*(evalTerm s e).size*(evalTerm s e).size*7:=by
    change (evalCode clockMul (fun j=>evalTerm (![widthT s,mul eight eight] j) e)).size=_
    rw [eval_vec2,clockMul_exact]
    have h:(evalTerm (mul eight eight) e)=64:=rfl
    rw [h]
    have hh:(64:Nat).size=7:=by change (2^6:Nat).size=7;rw [Nat.size_pow]
    rw [hh]
    have hh:(evalTerm (widthT s) e).size=4*(evalTerm s e).size*(evalTerm s e).size:=by
      change (evalCode clockMul (fun j=>evalTerm (![frameT s,s] j) e)).size=_
      rw [eval_vec2,clockMul_exact,frame_exact]
    rw [hh]
  rw [he,Nat.size_one,Nat.mul_one,radix,Nat.pow_mul]

def wordTrace (x s:Nat):Nat→TState
  | 0=>ready 0 0 0
  | j+1=>tokenStep (B s) (wordTrace x s j) (wordToken x j)

theorem parser_stage (x s L:Nat)
    (H:∀ j≤L,allFields s (wordTrace x s j) ∧
      (wordTrace x s j).count≤s.size ∧
      2*(wordTrace x s j).name+(wordTrace x s j).sign≤s.size):
  ∀ j≤L,stage (.compose z) parserStep ![x,s] j=encode s (wordTrace x s j) :=by
  intro j
  induction j with
  | zero=>intro _;rfl
  | succ j ih=>
    intro hj
    change evalCode parserStep (stepArgs (stage (.compose z) parserStep ![x,s] j) j ![x,s])=_
    rw [ih (by omega)]
    obtain ⟨ha,hb,hc⟩:=H j (by omega)
    exact parserStep_exact x s j _ ha hb hc

#print axioms stateField_exact
#print axioms packedToken_exact
#print axioms wordTokenT_exact
#print axioms parserStep_exact
#print axioms stateCap_exact
#print axioms parser_stage
end
end D2594
