import TokenCount
import ChainAdapter
namespace D2602
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms D2586 D2594
open NativeERSound2537
noncomputable section
set_option maxHeartbeats 3000000

-- Parser record layout: mode,name,sign,clause,max,count,db.
-- Outer record layout: db,count,max,tag,row0,row1,row2.
def parserField {n:Nat}(x s j:Term n):Term n:=
  stateField s (.app rawInit ![x,s]) j
def initialRowCode : Code 2:=.compose
  (packTerms (.var 1) [parserField (.var 0) (.var 1) (succ fiveT),
    parserField (.var 0) (.var 1) fiveT,parserField (.var 0) (.var 1) fourT,
    z,z,z,z])

def rawDB (s:Nat)(db:List Clause):Nat:=D2570.pack (B s) (db.map D2570.clauseMask)
def initialRow (s:Nat)(db:List Clause):Nat:=
  encodeState s (rawDB s db) db.length (maxVar db) 0 0 0 0

theorem raw_final_fields {x:Nat}{db:List Clause}(h:parseRaw x.bits=some db)
    (s:Nat)(hw:2*x.size+3≤s.size):
    allFields s (ready (maxVar db) db.length (rawDB s db)):=by
  obtain ⟨ts,ht,htrace⟩:=native_wordTrace h s
  have H:=invariant_of_width x s ts.length (by omega)
  have hF:allFields s (wordTrace x s ts.length):=(H ts.length (by omega)).1
  rw [htrace] at hF
  exact hF

theorem rawInitField_exact {x:Nat}{db:List Clause}(h:parseRaw x.bits=some db)
    (s:Nat)(hw:2*x.size+3≤s.size)
    (j:Term 2)(i a:Nat)(hj:evalTerm j ![x,s]=i)
    (ha:([0,0,0,0,maxVar db,db.length,rawDB s db]:List Nat)[i]?=some a):
    evalTerm (parserField (.var 0) (.var 1) j) ![x,s]=a:=by
  rw [parserField,stateField_exact,hj]
  have he:evalTerm (.app rawInit ![.var 0,.var 1]) ![x,s]=
      encode s (ready (maxVar db) db.length (rawDB s db)):=by
    change evalCode rawInit (fun j=>evalTerm (![.var 0,.var 1] j) ![x,s])=_
    rw [ATG.BinaryPVCompare.eval_vec2]
    exact rawInit_exact h s hw
  rw [he]
  change D2570.digit (radix s) (encode s (ready (maxVar db) db.length (rawDB s db))) i=a
  exact D2570.pack_digit ha (raw_final_fields h s hw)

theorem initialRow_width {x:Nat}{db:List Clause}(h:parseRaw x.bits=some db)
    (s:Nat)(hw:2*x.size+3≤s.size):
    ∀ a∈[rawDB s db,db.length,maxVar db,0,0,0,0],a < stateRadix s:=by
  have H:=raw_final_fields h s hw
  change ∀ a∈[0,0,0,0,maxVar db,db.length,rawDB s db],a < radix s at H
  intro a ha
  change a < radix s
  apply H
  simp at ha ⊢
  tauto

theorem initialRowCode_exact {x:Nat}{db:List Clause}(h:parseRaw x.bits=some db)
    (s:Nat)(hw:2*x.size+3≤s.size):
    evalCode initialRowCode ![x,s]=initialRow s db:=by
  change evalTerm (packTerms (.var 1)
    [parserField (.var 0) (.var 1) (succ fiveT),parserField (.var 0) (.var 1) fiveT,
      parserField (.var 0) (.var 1) fourT,z,z,z,z]) ![x,s]=_
  rw [packTerms_exact]
  simp only [List.map_cons,List.map_nil]
  rw [rawInitField_exact h s hw _ 6 _ rfl rfl,
      rawInitField_exact h s hw _ 5 _ rfl rfl,
      rawInitField_exact h s hw _ 4 _ rfl rfl]
  rfl

theorem initialRowCode_checked {x:Nat}{db:List Clause}(h:parseRaw x.bits=some db)
    (s:Nat)(hw:2*x.size+3≤s.size):
    let r:=evalCode initialRowCode ![x,s]
    r < outerBase s ∧ evalCode initializedStep ![0,0,r,s,r]=1 ∧
    stateDigit s r 0=rawDB s db ∧ stateDigit s r 1=db.length ∧ stateDigit s r 2=maxVar db:=by
  rw [initialRowCode_exact h s hw]
  have H:=initialRow_width h s hw
  obtain ⟨hb,hd⟩:=state_encode_exact s (rawDB s db) db.length (maxVar db) 0 0 0 0 H
  have he:=initialized_state_row s (rawDB s db) db.length (maxVar db) H
  exact ⟨hb,he⟩

-- Source-bound actual checker. The fifth input is now the actual raw
-- marked word, not a user supplied initial state guess.
def sourceStep : Code 5:=.compose
  (.app initializedStep ![.var 0,.var 1,.var 2,.var 3,
    .app initialRowCode ![.var 4,.var 3]])

theorem eval5 {n:Nat}(a b c d e:Term n)(v:Args n):
  (fun j=>evalTerm (![a,b,c,d,e] j) v)=![evalTerm a v,evalTerm b v,evalTerm c v,evalTerm d v,evalTerm e v]:=by
  funext j;cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>rw [Fin.eq_zero j];rfl

theorem sourceStep_exact {x:Nat}{db:List Clause}(h:parseRaw x.bits=some db)
    (s:Nat)(hw:2*x.size+3≤s.size)(i q r:Nat):
  evalCode sourceStep ![i,q,r,s,x]=1 ↔
    if i=0 then r=initialRow s db ∧ r < outerBase s else evalCode D2586.stepCode ![i,q,r,s]=1:=by
  change evalCode initializedStep (fun j=>evalTerm (![.var 0,.var 1,.var 2,.var 3,
    .app initialRowCode ![.var 4,.var 3]] j) ![i,q,r,s,x])=1 ↔ _
  rw [eval5]
  have he:evalTerm (.app initialRowCode ![.var 4,.var 3]) ![i,q,r,s,x]=initialRow s db:=by
    change evalCode initialRowCode (fun j=>evalTerm (![.var 4,.var 3] j) ![i,q,r,s,x])=_
    rw [ATG.BinaryPVCompare.eval_vec2]
    exact initialRowCode_exact h s hw
  rw [he]
  exact initializedStep_exact i q r s _

#print axioms raw_final_fields
#print axioms initialRow_width
#print axioms initialRowCode_exact
#print axioms initialRowCode_checked
#print axioms sourceStep_exact
end
end D2602
