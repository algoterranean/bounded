import PaperIVBalancedTypedTable1087

/-! Concrete standard serialization of one independently sized typed
acyclic circuit. Chart 0; input j+1; gate n+1+i; fresh zero index n+k+1.
The generated rows include the chart guards, each original typed gate,
and one zero pin. Exact evaluation and arbitrary-witness recovery. -/
namespace ATG.PaperIVBalanced1087
open ATG.TwoSorted FullFormula ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings
open PaperIVBalanced1079 PaperIVBalanced1080 PaperIVBalanced1078 PaperIVBalanced1083 PaperIVBalanced1085
open ATGPaperIIIV0Arith SparsePLSPoint

def codeWire {n k:Nat} : Wire n k→Nat
  | .inl none => 0
  | .inl (some j) => j.val+1
  | .inr i => n+1+i.val
def sourceR (n k:Nat) := n+k+1
def sourceM (n k:Nat) := n+k+1

theorem codeWire_bound {n k:Nat} (v:Wire n k) : codeWire v<sourceR n k := by
  cases v with
  | inl v=>cases v <;> simp [codeWire,sourceR] <;> omega
  | inr i=>simp [codeWire,sourceR];omega

def sourceBinaryRows {n k:Nat} (G:Program n k) : List (BinaryRow Nat) :=
  binaryRows (sourceR n k) ((sourceRows G).map (mapEquation codeWire))

theorem source_binary_length {n k:Nat} (G:Program n k) :
    (sourceBinaryRows G).length=sourceM n k := by
  rw [sourceBinaryRows,binary_rows_length,List.length_map,sourceRows_length]
  rfl

theorem source_binary_bounded {n k:Nat} (G:Program n k) :
    RowsBounded (sourceR n k) (sourceBinaryRows G) := by
  intro q hq
  unfold sourceBinaryRows binaryRows at hq
  rcases List.mem_cons.mp hq with rfl|hq
  · simp
  · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hq
    obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hu
    have hb (v:Wire n k):codeWire v≤sourceR n k:=Nat.le_of_lt (codeWire_bound v)
    cases g <;> simp [normalize,mapEquation,hb]

def sourceDescriptor {n k:Nat} (G:Program n k) : SEnv stdCanonical :=
  descriptor (sourceR n k) (sourceBinaryRows G)

theorem source_descriptor_WF {n k:Nat} (G:Program n k) :
    GateWF stdCanonical (sourceR n k) (sourceM n k) (sourceDescriptor G) := by
  rw [←source_binary_length G]
  exact descriptor_WF _ _ (source_binary_bounded G)

theorem source_binary_accepts {n k:Nat} (G:Program n k) (x:Nat→Bool) :
    (∀ q∈sourceBinaryRows G,q.accepts x) ↔
      x (sourceR n k)=false ∧ satisfiesRows (x∘codeWire) (sourceRows G) := by
  rw [sourceBinaryRows,binary_rows_exact]
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨hz,fun q hq=>(mapEquation_exact codeWire x q).mp
      (h _ (List.mem_map.mpr ⟨q,hq,rfl⟩))⟩
  · rintro ⟨hz,h⟩
    refine ⟨hz,?_⟩
    intro q hq
    obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hq
    exact (mapEquation_exact codeWire x g).mpr (h g hg)

def readInput (n:Nat) (W:stdCanonical.Str):Fin n→Bool := fun i=>readNat W (i.val+1)

theorem source_witness_eval {n k:Nat} (G:Program n k) (W:stdCanonical.Str)
    (h:GateWitness stdCanonical (sourceR n k) (sourceM n k) (sourceDescriptor G) W) :
    ∀ v,readNat W (codeWire v)=valuation G true (readInput n W) v := by
  rw [←source_binary_length G] at h
  obtain ⟨hl,hrows⟩:=(descriptor_witness _ _ (source_binary_bounded G) W).mp h
  obtain ⟨hz,he⟩:=(source_binary_accepts G (readNat W)).mp hrows
  have hc:readNat W (codeWire (chart:Wire n k))=true:=hl.2.2
  have hv:=valuation_unique G (readNat W∘codeWire) he
  have hv' : readNat W∘codeWire=valuation G true (readInput n W) := by
    rw [hv]
    have hh:(readNat W∘codeWire) (chart:Wire n k)=true:=hc
    rw [hh]
    rfl
  intro v
  exact congrFun hv' v

def assignment {n k:Nat} (G:Program n k) (x:Fin n→Bool) (j:Nat) : Bool :=
  if h0:j=0 then true
  else if h:j≤n then x ⟨j-1,by omega⟩
  else if h:j≤n+k then evalGate G true x ⟨j-(n+1),by omega⟩
  else false

theorem assignment_wire {n k:Nat} (G:Program n k) (x:Fin n→Bool) (v:Wire n k) :
    assignment G x (codeWire v)=valuation G true x v := by
  cases v with
  | inl v=>
    cases v with
    | none=>rfl
    | some i=>
      have h0:i.val+1≠0:=by omega
      have h1:i.val+1≤n:=by omega
      simp [assignment,codeWire,h0,h1,valuation]
  | inr i=>
    have h0:n+1+i.val≠0:=by omega
    have h1:¬n+1+i.val≤n:=by omega
    have h2:n+1+i.val≤n+k:=by omega
    simp [assignment,codeWire,h0,h1,h2,valuation]

theorem assignment_zero {n k:Nat} (G:Program n k) (x:Fin n→Bool) :
    assignment G x (sourceR n k)=false := by
  unfold assignment sourceR
  split <;> try omega
  split <;> try omega
  split <;> try omega
  rfl

def sourceVector {n k:Nat} (G:Program n k) (x:Fin n→Bool) : stdCanonical.Str :=
  canonWord (vectorWord (fun i:Fin (sourceR n k+1)=>assignment G x i.val))

theorem sourceVector_read {n k:Nat} (G:Program n k) (x:Fin n→Bool) (i:Nat) (hi:i≤sourceR n k) :
    readNat (sourceVector G x) i=assignment G x i := by
  change (trim (vectorWord (fun j:Fin (sourceR n k+1)=>assignment G x j.val))).getD i false=assignment G x i
  rw [trim_of_canon _ (vectorWord_canon _)]
  exact vectorWord_exact _ ⟨i,by omega⟩

theorem sourceVector_layout {n k:Nat} (G:Program n k) (x:Fin n→Bool) :
    VLayout stdCanonical (sourceR n k) (sourceVector G x) := by
  change (trim (vectorWord (fun i:Fin (sourceR n k+1)=>assignment G x i.val))).length≤sourceR n k+2 ∧
    rawBit (sourceR n k+1) (trim (vectorWord (fun i:Fin (sourceR n k+1)=>assignment G x i.val))) ∧
    rawBit 0 (trim (vectorWord (fun i:Fin (sourceR n k+1)=>assignment G x i.val)))
  rw [trim_of_canon _ (vectorWord_canon _)]
  exact ⟨by simp [vectorWord,sourceR],vectorWord_marker _,by exact (vectorWord_exact _ (⟨0,by omega⟩ : Fin (sourceR n k+1))).trans rfl⟩

theorem sourceVector_witness {n k:Nat} (G:Program n k) (x:Fin n→Bool) :
    GateWitness stdCanonical (sourceR n k) (sourceM n k) (sourceDescriptor G) (sourceVector G x) := by
  rw [←source_binary_length G]
  apply (descriptor_witness _ _ (source_binary_bounded G) _).mpr
  refine ⟨sourceVector_layout G x,?_⟩
  apply (source_binary_accepts G _).mpr
  have hz:=sourceVector_read G x (sourceR n k) (Nat.le_refl _)
  rw [assignment_zero G x] at hz
  refine ⟨hz,?_⟩
  have hval : readNat (sourceVector G x)∘codeWire=valuation G true x := by
    funext v
    exact (sourceVector_read G x _ (Nat.le_of_lt (codeWire_bound v))).trans (assignment_wire G x v)
  rw [hval]
  exact valuation_satisfies G true x (fun _=>Or.inl rfl)

theorem sourceVector_input {n k:Nat} (G:Program n k) (x:Fin n→Bool) :
    readInput n (sourceVector G x)=x := by
  funext i
  exact (sourceVector_read G x _ (Nat.le_of_lt (codeWire_bound (input i:Wire n k)))).trans
    (assignment_wire G x (input i:Wire n k))

end ATG.PaperIVBalanced1087
