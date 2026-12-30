import Packing2634
namespace D2706
open D2634

-- Literal D2634 constant prefix: !input0, one, zero.
def constRows (N:Nat):Rows := [(0,0),(0,N),(N+1,N+1)]
def selector (N:Nat)(b:Bool):Row :=
  let p:=if b then N+2 else N+1
  (p,p)
def template (N:Nat)(bits:List Bool)(suffix:Rows):Rows :=
  constRows N ++ (bits.map (selector N) ++ suffix)

def observed (N width c i:Nat):Bool :=
  decide (wireIndex width c (2*(3+i))=N+2)

def encoded (N width:Nat)(bits:List Bool)(suffix:Rows):Nat :=
  packed width (template N bits suffix)

theorem selector_field (N width:Nat)(bits:List Bool)(suffix:Rows)(i:Nat)(hi:i<bits.length)
    (H:∀ a∈flattenRows (template N bits suffix),a<2^width):
    observed N width (encoded N width bits suffix) i=bits[i] := by
  have hj:3+i<(template N bits suffix).length:=by
    simp [template,constRows]
    omega
  have h:=((packed_fields width (template N bits suffix) H).2 (3+i) hj).1
  have he:(template N bits suffix)[3+i]=selector N (bits[i]):=by
    have hleft:(constRows N).length≤3+i:=by simp [constRows]
    unfold template
    rw [List.getElem_append_right hleft]
    have hidx:3+i-(constRows N).length=i:=by simp [constRows]
    simp only [hidx]
    rw [List.getElem_append_left (by simpa using hi),List.getElem_map]
  unfold observed encoded
  rw [h,he]
  unfold selector
  cases bits[i] <;> simp

-- Finite coordinate extraction is actual literal selector field reads.
def decode (N width c m:Nat):List Bool :=
  List.ofFn (fun i:Fin m=>observed N width c i)

theorem decode_encode (N width:Nat)(bits:List Bool)(suffix:Rows)
    (H:∀ a∈flattenRows (template N bits suffix),a<2^width):
    decode N width (encoded N width bits suffix) bits.length=bits := by
  apply List.ext_get
  · simp [decode]
  · intro n hn1 hn2
    change (decode N width (encoded N width bits suffix) bits.length)[n]=bits[n]
    simp only [decode,List.getElem_ofFn]
    exact selector_field N width bits suffix n hn2 H

-- Guard regeneration: exact code equality, not only output equality.
def Guard (N width c m:Nat)(suffix:Rows):Prop :=
  c=encoded N width (decode N width c m) suffix

theorem guard_encode (N width:Nat)(bits:List Bool)(suffix:Rows)
    (H:∀ a∈flattenRows (template N bits suffix),a<2^width):
    Guard N width (encoded N width bits suffix) bits.length suffix:=by
  unfold Guard
  rw [decode_encode N width bits suffix H]

theorem guard_exact (N width c m:Nat)(suffix:Rows)(h:Guard N width c m suffix):
    (decode N width c m).length=m ∧ c=encoded N width (decode N width c m) suffix:=by
  exact ⟨by simp [decode],h⟩

-- Constant-selector gate semantics on the actual NAND gate definition.
theorem selector_signal (N:Nat)(v:List Bool)(b:Bool)
    (h1:v.getD (N+1) false=true)(h0:v.getD (N+2) false=false):
    nand (v.getD (selector N b).1 false) (v.getD (selector N b).2 false)=b:=by
  cases b
  · change nand (v.getD (N+1) false) (v.getD (N+1) false)=false
    rw [h1];rfl
  · change nand (v.getD (N+2) false) (v.getD (N+2) false)=true
    rw [h0];rfl

theorem constants_signal (N:Nat)(x:List Bool)(hx:x.length=N)(hN:0<N):
    (run x (constRows N)).getD (N+1) false=true ∧
    (run x (constRows N)).getD (N+2) false=false:=by
  let v0:=run x [(0,0)]
  let v1:=run v0 [(0,N)]
  let v2:=run v1 [(N+1,N+1)]
  have hl0:v0.length=N+1:=by rw [show v0=run x [(0,0)] by rfl,run_length,hx];rfl
  have hl1:v1.length=N+2:=by rw [show v1=run v0 [(0,N)] by rfl,run_length,hl0];rfl
  have h0:v0.getD N false=(!x.getD 0 false):=by
    change (run x (notRows 0)).getD N false=_
    rw [←hx,emitted_not]
  have hinput:v0.getD 0 false=x.getD 0 false:=run_old x [(0,0)] 0 (by omega)
  have h1:v1.getD (N+1) false=true:=by
    change (run v0 [(0,N)]).getD (N+1) false=_
    rw [←hl0,emitted_nand,hinput,h0]
    cases x.getD 0 false <;> rfl
  have h2:v2.getD (N+2) false=false:=by
    change (run v1 [(N+1,N+1)]).getD (N+2) false=_
    rw [←hl1,emitted_nand,h1]
    rfl
  change v2.getD (N+1) false=true ∧ v2.getD (N+2) false=false
  exact ⟨(run_old v1 [(N+1,N+1)] _ (by omega)).trans h1,h2⟩

theorem selector_run (N:Nat)(v:List Bool)(bits:List Bool)
    (hpos:N+2<v.length)(h1:v.getD (N+1) false=true)
    (h0:v.getD (N+2) false=false):
    run v (bits.map (selector N))=v++bits:=by
  induction bits generalizing v with
  | nil=>simp [run]
  | cons b bs ih=>
    have he:evalGate v (selector N b)=v++[b]:=by
      unfold evalGate
      rw [selector_signal N v b h1 h0]
    change run (evalGate v (selector N b)) (bs.map (selector N))=_
    rw [he,ih]
    · simp [List.append_assoc]
    · simp;omega
    · rw [getD_append_old _ _ _ (by omega),h1]
    · rw [getD_append_old _ _ _ hpos,h0]

#print axioms constants_signal
#print axioms selector_run
#print axioms selector_field
#print axioms decode_encode
#print axioms guard_encode
#print axioms guard_exact
#print axioms selector_signal
end D2706
