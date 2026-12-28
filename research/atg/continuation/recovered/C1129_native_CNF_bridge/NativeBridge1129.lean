import NativeLayout1129
namespace NativeBridge1129
open NativeGrammar1129 NativeCircuit1129 NativeLayout1129

def fired (a : Nat→Bool) (c : ClauseBlock) (ls : List LitBlock) : Prop :=
    ∃ l∈ls,c.lo≤l.pos ∧ l.endAt≤c.hi ∧ a l.name=l.pol

theorem emitted_names (s : Nat) (c : NativeCircuit1129.Clause) :
    (emitLits s c).map (fun l=>(l.name,l.pol))=c := by
  induction c generalizing s with
  | nil => rfl
  | cons l ls ih => simp [emitLits,ih]

theorem emitted_lit_hit (s : Nat) (c : NativeCircuit1129.Clause) (a : Nat→Bool) :
    clauseVal a c=true ↔ ∃ l∈emitLits s c,a l.name=l.pol := by
  conv => lhs; rw [←emitted_names s c]
  simp [clauseVal,litVal,List.any_eq_true]

theorem head_fired (s : Nat) (c : NativeCircuit1129.Clause) (f : NativeCircuit1129.CNF) (a : Nat→Bool) :
    fired a ⟨s,s+1+interiorLen c⟩ (allLits s (c::f)) ↔ clauseVal a c=true := by
  rw [emitted_lit_hit (s+1)]
  constructor
  · rintro ⟨l,hl,ha,hb,hv⟩
    simp only [allLits,List.mem_append] at hl
    rcases hl with hl|hl
    · exact ⟨l,hl,hv⟩
    · have h:=all_lits_bounds (s+2+interiorLen c) f l hl
      simp at hb
      unfold LitBlock.endAt at hb
      omega
  · rintro ⟨l,hl,hv⟩
    have h:=emit_lit_bounds (s+1) c l hl
    exact ⟨l,by simp [allLits,hl],by simp;omega,by simp;omega,hv⟩

theorem tail_fired (s : Nat) (c : NativeCircuit1129.Clause) (f : NativeCircuit1129.CNF)
    (a : Nat→Bool) (d : ClauseBlock) (hd:d∈emitClauses (s+2+interiorLen c) f) :
    fired a d (allLits s (c::f)) ↔ fired a d (allLits (s+2+interiorLen c) f) := by
  constructor
  · rintro ⟨l,hl,hlo,hhi,hv⟩
    simp only [allLits,List.mem_append] at hl
    rcases hl with hl|hl
    · have h1:=emit_lit_bounds (s+1) c l hl
      have h2:=emit_clause_bounds (s+2+interiorLen c) f d hd
      unfold LitBlock.endAt at *
      omega
    · exact ⟨l,hl,hlo,hhi,hv⟩
  · rintro ⟨l,hl,hlo,hhi,hv⟩
    exact ⟨l,by simp [allLits,hl],hlo,hhi,hv⟩

theorem all_emitted_hit (s : Nat) (f : NativeCircuit1129.CNF) (a : Nat→Bool) :
    (∀ c∈emitClauses s f,fired a c (allLits s f)) ↔ cnfVal a f=true := by
  induction f generalizing s with
  | nil => simp [emitClauses,cnfVal]
  | cons c f ih =>
    change _ ↔ (clauseVal a c && cnfVal a f)=true
    rw [Bool.and_eq_true,←ih (s+2+interiorLen c),←head_fired s c f a]
    constructor
    · intro h
      refine ⟨h _ (by simp [emitClauses]),?_⟩
      intro d hd
      exact (tail_fired s c f a d hd).mp (h d (by simp [emitClauses,hd]))
    · rintro ⟨h,ht⟩ d hd
      simp only [emitClauses,List.mem_cons] at hd
      rcases hd with rfl|hd
      · exact h
      · exact (tail_fired s c f a d hd).mpr (ht d hd)

theorem raw_sat_exact (f : NativeCircuit1129.CNF) (a : Nat→Bool) :
    (∀ s e,RawClause (emitToken f) (totalLen f) s e→Hit (emitToken f) a s e) ↔ cnfVal a f=true := by
  rw [global_sat_exact (literalLayout f) a]
  exact all_emitted_hit 0 f a

-- Direct bit emitted word: three bits of each exact interval token, marker.
def physicalFromLayout (f : NativeCircuit1129.CNF) : List Bool :=
    ((List.range (totalLen f)).map (emitToken f)).flatMap bitsOf ++ [true]

theorem interior_length (c : NativeCircuit1129.Clause) :
    interiorLen c=(c.flatMap litTokens).length := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [interiorLen,List.flatMap_cons,List.length_append,lit_token_length,ih]

theorem total_length (f : NativeCircuit1129.CNF) : totalLen f=(tokens f).length := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    rw [totalLen,interior_length c,ih]
    change 2+(c.flatMap litTokens).length+(tokens f).length=(clauseTokens c ++ tokens f).length
    simp only [List.length_append,clauseTokens,List.length_cons,List.length_nil]
    omega

theorem physical_width_exact (f : NativeCircuit1129.CNF) :
    (physicalFromLayout f).length=3*totalLen f+1 := by
  rw [physicalFromLayout,List.length_append,bits_length]
  simp

theorem global_grammar (f : NativeCircuit1129.CNF) :
   (∀ j<totalLen f,emitToken f j≤5) ∧
   ∀ j<totalLen f,∃ s e,s≤j ∧ j≤e ∧ RawClause (emitToken f) (totalLen f) s e := by
  exact ⟨fun j h=>token_range (literalLayout f) h,fun j h=>raw_global_cover (literalLayout f) j h⟩

theorem exact_circuit_raw (gs : List Gate) (o m : Nat) (a : Nat→Bool) :
    let f:=compile gs o m
    (∀ s e,RawClause (emitToken f) (totalLen f) s e→Hit (emitToken f) a s e) ↔
    (∀ i (h:i<gs.length),a i=gateValue a i gs[i]) ∧ a o=true := by
  dsimp only
  rw [raw_sat_exact,compile_exact]

theorem all_emitted_names (s : Nat) (f : NativeCircuit1129.CNF) :
    (allLits s f).map (fun l=>(l.name,l.pol))=f.flatten := by
  induction f generalizing s with
  | nil => rfl
  | cons c f ih => simp [allLits,emitted_names,ih]

theorem names_bound (z m : Nat) (gs : List Gate) (hsize:z+gs.length≤m+1)
    (ht:Topological z gs) :
    ∀ c∈blocks z gs,∀ l∈c,l.1≤m := by
  induction gs generalizing z with
  | nil => simp [blocks]
  | cons g gs ih =>
    intro c hc l hl
    simp only [blocks,List.mem_append] at hc
    rcases hc with hc|hc
    · apply gate_lit_bound g z m (by simp at hsize;omega) _ c hc l hl
      intro j hj
      have h:=ht 0 (by simp) j (by simpa using hj)
      simp at h
      simp at hsize
      omega
    · have ht' : Topological (z+1) gs := by
        intro i hi j hj
        have h:=ht (i+1) (by simpa using hi) j (by simpa using hj)
        omega
      exact ih (z+1) (by simp at hsize;omega) ht' c hc l hl

theorem compiler_cap (gs : List Gate) (o m : Nat) (hsize:gs.length≤m+1)
    (ho:o≤m) (ht:Topological 0 gs) :
    (∀ l∈allLits 0 (compile gs o m),l.name≤m) ∧
    (∃ l∈allLits 0 (compile gs o m),l.name=m) := by
  constructor
  · intro l hl
    have hm : (l.name,l.pol)∈(compile gs o m).flatten := by
      rw [←all_emitted_names 0 (compile gs o m)]
      exact List.mem_map.mpr ⟨l,hl,rfl⟩
    obtain ⟨c,hc,hm⟩:=List.mem_flatten.mp hm
    simp only [compile,List.mem_append] at hc
    rcases hc with hc|hc
    · exact names_bound 0 m gs (by omega) ht c hc _ hm
    · simp at hc
      rcases hc with rfl|rfl
      · simp at hm
        exact hm.1 ▸ ho
      · simp [maxTag] at hm
        rcases hm with h|h <;> omega
  · have h : (m,true)∈(compile gs o m).flatten := by
      apply List.mem_flatten.mpr
      exact ⟨maxTag m,by simp [compile],by simp [maxTag]⟩
    rw [←all_emitted_names 0 (compile gs o m)] at h
    obtain ⟨l,hl,he⟩:=List.mem_map.mp h
    exact ⟨l,hl,congrArg Prod.fst he⟩

theorem exact_maximum_raw (gs : List Gate) (o m : Nat) (hsize:gs.length≤m+1)
    (ho:o≤m) (ht:Topological 0 gs) :
    let f:=compile gs o m
    (∀ s e i n p,RawClause (emitToken f) (totalLen f) s e→RawLit (emitToken f) s e i n p→n≤m) ∧
    (∃ s e i p,RawClause (emitToken f) (totalLen f) s e ∧ RawLit (emitToken f) s e i m p) := by
  obtain ⟨hb,hm⟩:=compiler_cap gs o m hsize ho ht
  exact cap_exact (literalLayout (compile gs o m)) m hb hm

#print axioms all_emitted_names
#print axioms names_bound
#print axioms compiler_cap
#print axioms exact_maximum_raw
#print axioms emitted_names
#print axioms emitted_lit_hit
#print axioms head_fired
#print axioms tail_fired
#print axioms all_emitted_hit
#print axioms raw_sat_exact
#print axioms interior_length
#print axioms total_length
#print axioms physical_width_exact
#print axioms global_grammar
#print axioms exact_circuit_raw
end NativeBridge1129
