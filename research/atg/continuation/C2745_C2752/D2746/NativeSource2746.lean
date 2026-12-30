import GuardedInverse2706
namespace D2746
open D2634 D2706

def shiftRows (q:Nat) (rs:Rows):Rows := rs.map (fun r=>(q+r.1,q+r.2))

theorem shifted_getD (v x:List Bool) (i:Nat) :
    (v++x).getD (v.length+i) false=x.getD i false := by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  simp

-- Arbitrary literal NAND code (all aliases preserved), after adding
-- the address/constant preamble. No gate-value assumption.
theorem shifted_run (v x:List Bool) (rs:Rows) :
    run (v++x) (shiftRows v.length rs)=v++run x rs := by
  induction rs generalizing x with
  | nil=>simp [shiftRows,run]
  | cons ab rs ih=>
    cases ab with
    | mk a b =>
      change run (evalGate (v++x) (v.length+a,v.length+b))
        (shiftRows v.length rs)=v++run (evalGate x (a,b)) rs
      have he:evalGate (v++x) (v.length+a,v.length+b)=v++evalGate x (a,b):=by
        change (v++x)++[nand ((v++x).getD (v.length+a) false)
          ((v++x).getD (v.length+b) false)]=v++(x++[nand (x.getD a false) (x.getD b false)])
        rw [shifted_getD,shifted_getD,List.append_assoc]
      rw [he,ih]

def sourceRows (N:Nat) (key:List Bool) (rs:Rows) : Rows :=
  constRows N ++ key.map (selector N) ++ shiftRows (N+3) rs

theorem hardwired_data_source (N:Nat) (addr key:List Bool) (rs:Rows)
    (hN:0<N) (ha:addr.length=N) :
    run addr (sourceRows N key rs)=run addr (constRows N)++run key rs := by
  let v := run addr (constRows N)
  have hv : v.length=N+3 := by simp [v,run_length,constRows,ha]
  obtain ⟨ht,hf⟩ := constants_signal N addr ha hN
  unfold sourceRows
  rw [run_append,run_append]
  change run (run v (key.map (selector N))) (shiftRows (N+3) rs)=_
  rw [selector_run N v key (by omega) ht hf,←hv,shifted_run]

theorem source_wire_value (N:Nat) (addr key:List Bool) (rs:Rows)
    (hN:0<N) (ha:addr.length=N) (i:Nat) :
    (run addr (sourceRows N key rs)).getD (N+3+i) false=(run key rs).getD i false := by
  rw [hardwired_data_source N addr key rs hN ha]
  have hv:(run addr (constRows N)).length=N+3:=by simp [run_length,constRows,ha]
  rw [←hv,shifted_getD]

def selected (x:Nat) (offset:Nat) : List Bool → Bool
  | []=>false
  | b::bs=>(decide (x=offset) && b) || selected x (offset+1) bs

theorem selected_before (x off:Nat) (v:List Bool) (h:x<off):selected x off v=false:=by
  induction v generalizing off with
  | nil=>rfl
  | cons b bs ih=>simp [selected,show x≠off by omega,ih (off+1) (by omega)]

theorem selected_exact (off i:Nat) (v:List Bool) (h:i<v.length):
    selected (off+i) off v=v[i] := by
  induction v generalizing off i with
  | nil=>simp at h
  | cons b bs ih=>
    cases i with
    | zero=>simp [selected,selected_before off (off+1) bs (by omega)]
    | succ i=>
      have hh : i<bs.length := by simp at h;omega
      have he : off+(i+1)=(off+1)+i:=by omega
      simp [selected,show off+1+i≠off by omega,he,ih (off+1) i hh]

-- A fixed proof-source student can see the actual packed code replies.
-- Translate each teacher's original seed by the genuine code compiler.
def responseHistory {S C:Type} (encode:S→C) (seeds:List S) := seeds.map encode
def sourceStudent {S C Y:Type} (student:List C→Y) (encode:S→C) (seeds:List S):Y :=
    student (responseHistory encode seeds)

theorem transcript_step {S C Y:Type} (encode:S→C) (out:C→Y) (orig:S→Y)
    (exactOut:∀ s,out (encode s)=orig s) (student:List C→Y)
    (seeds:List S) (s:S)
    (h:orig s=sourceStudent student encode seeds) :
    out (encode s)=student (responseHistory encode seeds):=by
  rw [exactOut];exact h

theorem transcript_all {S C Y:Type} (encode:S→C) (out:C→Y) (orig:S→Y)
    (exactOut:∀ s,out (encode s)=orig s) (student:List C→Y)
    (seeds:List S)
    (h:∀ i (hi:i<seeds.length),orig seeds[i]=sourceStudent student encode (seeds.take i)) :
    ∀ i (hi:i<seeds.length),out (encode seeds[i])=student ((responseHistory encode seeds).take i):=by
  intro i hi
  rw [exactOut]
  rw [h i hi]
  simp [sourceStudent,responseHistory,List.map_take]

#print axioms shifted_getD
#print axioms shifted_run
#print axioms hardwired_data_source
#print axioms source_wire_value
#print axioms selected_before
#print axioms selected_exact
#print axioms transcript_step
#print axioms transcript_all
end D2746
