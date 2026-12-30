import TaggedTFNP2803

namespace Z2811
open ATG.PaperII Z2803

-- A unary-delimited index nested in the literal-sign payload. Kind 0
-- selects one search class, kind 1 selects a second.
def request (b:Bool)(i:Nat)(x:Word):Word:=b::(List.replicate i false++true::x)
def indexScan : Nat→Word→Option (Nat×Word)
  | _,[]=>none
  | i,false::tail=>indexScan (i+1) tail
  | i,true::tail=>some (i,tail)
def requestRead : Word→Option (Bool×Nat×Word)
  | []=>none
  | b::tail=>(indexScan 0 tail).map (fun ix=>(b,ix.1,ix.2))

theorem index_roundtrip (i k:Nat)(x:Word):
    indexScan k (List.replicate i false++true::x)=some (k+i,x):=by
  induction i generalizing k with
  | zero=>rfl
  | succ i ih=>
    simp only [List.replicate_succ,List.cons_append,indexScan,ih]
    rw [show k+1+i=k+(i+1) by omega]

theorem request_roundtrip (b:Bool)(i:Nat)(x:Word):requestRead (request b i x)=some (b,i,x):=by
  simp [requestRead,request,index_roundtrip]

def switchedTag (old R0 R1:Checker)(A B:Nat→Bool)(F z:Word):Bool:=
  match tagRead F with
  | none=>old F z
  | some payload=>
    match requestRead payload with
    | none=>z.isEmpty
    | some (false,i,x)=>if A i then R0 x z else z.isEmpty
    | some (true,i,x)=>if B i then R1 x z else z.isEmpty

def special (b:Bool)(i:Nat)(x:Word):Word:=tagRaw (request b i x)

theorem special_input (old R0 R1:Checker)(A B:Nat→Bool)(b:Bool)(i:Nat)(x z:Word):
    switchedTag old R0 R1 A B (special b i x) z=
      if b then (if B i then R1 x z else z.isEmpty) else (if A i then R0 x z else z.isEmpty):=by
  cases b <;> simp [switchedTag,special,tag_roundtrip,request_roundtrip]

theorem switch_sound (old R0 R1:Checker)(A B:Nat→Bool)(h:Sound old):
    Sound (switchedTag old R0 R1 A B):=by
  intro F z hz a
  cases htag:tagRead F with
  | none=>exact h F z (by simpa [switchedTag,htag] using hz) a
  | some payload=>rw [tag_sound F payload htag];exact tag_unsat payload a

theorem switch_complete (old R0 R1:Checker)(A B:Nat→Bool)(h:Complete old)
    (h0:∀x,∃z,R0 x z=true)(h1:∀x,∃z,R1 x z=true):
    Complete (switchedTag old R0 R1 A B):=by
  intro F hf ha
  cases hd:tagRead F with
  | none=>obtain ⟨z,hz⟩:=h F hf ha;exact ⟨z,by simpa [switchedTag,hd] using hz⟩
  | some payload=>
    cases hr:requestRead payload with
    | none=>exact ⟨[],by simp [switchedTag,hd,hr]⟩
    | some bx=>
      rcases bx with ⟨b,i,x⟩
      cases b
      · cases hs:A i with
        | false=>exact ⟨[],by simp [switchedTag,hd,hr,hs]⟩
        | true=>obtain ⟨z,hz⟩:=h0 x;exact ⟨z,by simpa [switchedTag,hd,hr,hs] using hz⟩
      · cases hs:B i with
        | false=>exact ⟨[],by simp [switchedTag,hd,hr,hs]⟩
        | true=>obtain ⟨z,hz⟩:=h1 x;exact ⟨z,by simpa [switchedTag,hd,hr,hs] using hz⟩

def projectSwitch (C D:Nat→Bool)(F z:Word):Word:=
  match tagRead F with
  | none=>z
  | some payload=>
    match requestRead payload with
    | none=>[]
    | some (false,i,_)=>if C i then z else []
    | some (true,i,_)=>if D i then z else []

theorem subset_transfer (old R0 R1:Checker)(A B C D:Nat→Bool)
    (hA:∀i,C i=true→A i=true)(hB:∀i,D i=true→B i=true)
    (F z:Word)(h:switchedTag old R0 R1 A B F z=true):
    switchedTag old R0 R1 C D F (projectSwitch C D F z)=true:=by
  cases hd:tagRead F with
  | none=>simpa [switchedTag,projectSwitch,hd] using h
  | some payload=>
    cases hr:requestRead payload with
    | none=>simp [switchedTag,projectSwitch,hd,hr]
    | some bx=>
      rcases bx with ⟨b,i,x⟩
      cases b
      · cases hc:C i with
        | false=>simp [switchedTag,projectSwitch,hd,hr,hc]
        | true=>simpa [switchedTag,projectSwitch,hd,hr,hc,hA i hc] using h
      · cases hc:D i with
        | false=>simp [switchedTag,projectSwitch,hd,hr,hc]
        | true=>simpa [switchedTag,projectSwitch,hd,hr,hc,hB i hc] using h

theorem missing_first_extract (old R0 R1:Checker)(A B C D:Nat→Bool)
    (i:Nat)(x y:Word)(ha:A i=false)(hc:C i=true):
    switchedTag old R0 R1 A B (special false i x) []=true ∧
    (switchedTag old R0 R1 C D (special false i x) y=true↔R0 x y=true):=by
  simp [special_input,ha,hc]

theorem missing_second_extract (old R0 R1:Checker)(A B C D:Nat→Bool)
    (i:Nat)(x y:Word)(hb:B i=false)(hd:D i=true):
    switchedTag old R0 R1 A B (special true i x) []=true ∧
    (switchedTag old R0 R1 C D (special true i x) y=true↔R1 x y=true):=by
  simp [special_input,hb,hd]

-- If target second coordinate is contained, first coordinate may be
-- translated by ONE call to R0; all other cases merely copy or default.
def searchPayload0 (F:Word):Word:=
  match tagRead F with
  | none=>[]
  | some p=>match requestRead p with
    | some (false,_,x)=>x
    | _=>[]
def PLSOut (C D:Nat→Bool)(F z y:Word):Word:=
  match tagRead F with
  | none=>z
  | some p=>match requestRead p with
    | some (false,i,_)=>if C i then y else []
    | some (true,i,_)=>if D i then z else []
    | none=>[]

theorem first_search_transfer (old R0 R1:Checker)(A B C D:Nat→Bool)
    (hb:∀i,D i=true→B i=true)(F z y:Word)
    (hs:switchedTag old R0 R1 A B F z=true)
    (hy:R0 (searchPayload0 F) y=true):
    switchedTag old R0 R1 C D F (PLSOut C D F z y)=true:=by
  cases hd:tagRead F with
  | none=>simpa [switchedTag,PLSOut,hd] using hs
  | some p=>
    cases hr:requestRead p with
    | none=>simp [switchedTag,PLSOut,hd,hr]
    | some bx=>
      rcases bx with ⟨b,i,x⟩
      cases b
      · cases hc:C i with
        | false=>simp [switchedTag,PLSOut,hd,hr,hc]
        | true=>simpa [switchedTag,PLSOut,searchPayload0,hd,hr,hc] using hy
      · cases hc:D i with
        | false=>simp [switchedTag,PLSOut,hd,hr,hc]
        | true=>simpa [switchedTag,PLSOut,hd,hr,hc,hb i hc] using hs

#print axioms request_roundtrip
#print axioms special_input
#print axioms switch_sound
#print axioms switch_complete
#print axioms subset_transfer
#print axioms missing_first_extract
#print axioms missing_second_extract
#print axioms first_search_transfer
end Z2811
