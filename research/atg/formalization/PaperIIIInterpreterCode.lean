import PaperIIIModNative

namespace ATGPaperIIIInterpreterCode
open PaperI.Native ATGPaperIIIModNative
set_option linter.unusedSimpArgs false

/-- Exact manuscript B: phase 0..95 is least significant; buffer is
    big-endian collected opcode, role 0 means physical A is source;
    mode 0 AND, 1 OR; accumulator bit. -/
def Bq : Nat := 96*16*2*2*2
def state (phase op role mode acc : Nat) : Nat := phase+96*(op+16*(role+2*(mode+2*acc)))
def phase (s : Nat) := s%96
def opcode (s : Nat) := s/96%16
def role (s : Nat) := s/1536%2
def mode (s : Nat) := s/3072%2
def acc (s : Nat) := s/6144%2

theorem state_bound (p o r m a : Nat) (hp : p<96) (ho : o<16) (hr : r<2) (hm : m<2) (ha : a<2) :
    state p o r m a<Bq := by unfold state Bq; omega

theorem state_decode (p o r m a : Nat) (hp : p<96) (ho : o<16) (hr : r<2) (hm : m<2) (ha : a<2) :
    phase (state p o r m a)=p ∧ opcode (state p o r m a)=o ∧
    role (state p o r m a)=r ∧ mode (state p o r m a)=m ∧ acc (state p o r m a)=a := by
  unfold phase opcode role mode acc state
  omega

theorem state_encode (s : Nat) (hs : s<Bq) :
    state (phase s) (opcode s) (role s) (mode s) (acc s)=s := by
  unfold phase opcode role mode acc state Bq at *
  omega

def bitInput (i : Nat) := if i=2 then 1 else 0
def tritBit (a : Nat) := if a=2 then 1 else 0
def sample (p : Nat) : Bool := p=5 || p=29 || p=53 || p=77
def foldBit (m a b : Nat) := if m=0 then a*b else max a b

/-- Fields of one instruction: destination role/mode/accumulator,
    source and destination writes and moves, input moves right. -/
def command (o r m a u v : Nat) : Row :=
  let src := if r=0 then u else v
  let dst := if r=0 then v else u
  let nextRole := if o=9 then 1-r else r
  let nextMode := if o=3 then 1 else if o=4 then 0 else m
  let nextAcc := if o=3 then 0 else if o=4 then 1 else if o=6 then foldBit m a (tritBit src) else a
  let writeS := if o<2 then o+1 else src
  let writeD := if o=7 then a+1 else dst
  let moveS := if o<2 ∨ o=5 ∨ o=6 then 2 else if o=2 then 0 else 1
  let moveD := if o=7 then 2 else if o=8 then 0 else 1
  let wA := if r=0 then writeS else writeD
  let wB := if r=0 then writeD else writeS
  let hA := if r=0 then moveS else moveD
  let hB := if r=0 then moveD else moveS
  ⟨state 0 0 nextRole nextMode nextAcc,[wA,wB,2,hA,hB,0]⟩

/-- The ordinary native 36-case row update. Only row 96 acts on work.
    Right sentinel emits 1 and accepts. Left sentinel only advances input. -/
def BRow (s i u v : Nat) : Row :=
  if i=0 then ⟨s,[u,v,2,1,1,0]⟩
  else if i=3 then ⟨Bq,[u,v,1,1,1,2]⟩
  else if phase s=95 then command (opcode s) (role s) (mode s) (acc s) u v
  else ⟨state (phase s+1) (if sample (phase s) then (opcode s*2+bitInput i)%16 else opcode s)
        (role s) (mode s) (acc s),[u,v,2,1,1,0]⟩

theorem command_legal (o r m a u v : Nat) (ho : o<16) (hr : r<2) (hm : m<2) (ha : a<2)
    (hu : u<3) (hv : v<3) : rowOK .search Bq (command o r m a u v)=true := by
  apply (rowOK_iff .search Bq _).mpr
  have hR : (if o=9 then 1-r else r)<2 := by split <;> omega
  have hM : (if o=3 then 1 else if o=4 then 0 else m)<2 := by split <;> first | omega | (split <;> omega)
  have hF : foldBit m a (tritBit (if r=0 then u else v))<2 := by
    unfold foldBit tritBit
    split <;> split <;> split <;> (try simp only [Nat.mul_zero,Nat.mul_one]) <;> omega
  have hA : (if o=3 then 0 else if o=4 then 1 else if o=6 then foldBit m a (tritBit (if r=0 then u else v)) else a)<2 := by
    split <;> first | omega | (split <;> first | omega | (split <;> omega))
  have hd := state_bound 0 0 _ _ _ (by decide) (by decide) hR hM hA
  refine ⟨?_,by simp [command,fields],?_⟩
  · change state 0 0 _ _ _ ≤ Bq+1
    omega
  intro j hj
  simp [command] at hj
  rcases hj with h|h|h|h|h|h <;> subst j
  all_goals first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> omega)))

theorem BRow_legal (s i u v : Nat) (hs : s<Bq) (hu : u<3) (hv : v<3) :
    rowOK .search Bq (BRow s i u v)=true := by
  unfold BRow
  split
  · apply (rowOK_iff .search Bq _).mpr; simp [fields,hu,hv]; omega
  split
  · apply (rowOK_iff .search Bq _).mpr; simp [fields,hu,hv]
  have hp : phase s<96 := Nat.mod_lt _ (by decide)
  have ho : opcode s<16 := Nat.mod_lt _ (by decide)
  have hr : role s<2 := Nat.mod_lt _ (by decide)
  have hm : mode s<2 := Nat.mod_lt _ (by decide)
  have ha : acc s<2 := Nat.mod_lt _ (by decide)
  split
  · exact command_legal _ _ _ _ _ _ ho hr hm ha hu hv
  · apply (rowOK_iff .search Bq _).mpr
    have hO : (if sample (phase s) then (opcode s*2+bitInput i)%16 else opcode s)<16 := by
      split
      · exact Nat.mod_lt _ (by decide)
      · exact ho
    have hP : phase s+1<96 := by omega
    have hd := state_bound _ _ _ _ _ hP hO hr hm ha
    simp [fields,hu,hv];omega

def BRows : List Row := (List.range (Bq*36)).map fun j=>BRow (j/36) (j/9%4) (j/3%3) (j%3)
def BCode : Code := ⟨Bq,BRows⟩
def BMarked : Bits := mark (List.replicate Bq true++false::BRows.flatMap (rowWord Bq))

theorem BRows_length : BRows.length=Bq*scans .search := by simp [BRows,search_scans]
theorem BRows_legal : ∀ r∈BRows,rowOK .search Bq r=true := by
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  have hj' := List.mem_range.mp hj
  exact BRow_legal _ _ _ _ (by omega) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem fixed_table_valid (q : Nat) (L : List Row) (hq : 0<q)
    (hl : L.length=q*scans .search) (H : ∀ r∈L,rowOK .search q r=true) :
    parseMarked .search (mark (List.replicate q true++false::L.flatMap (rowWord q)))=some ⟨q,L⟩ := by
  unfold parseMarked
  rw [unmark_mark]
  apply parseRaw_exact.mpr
  refine ⟨L.flatMap (rowWord q),rfl,hq,?_,?_,H⟩
  · rw [body_length _ _ H,hl]
  · exact (bodyRows_exact _ _ H hl).symm

theorem BCode_valid : parseMarked .search BMarked=some BCode :=
  fixed_table_valid Bq BRows (by decide) BRows_length BRows_legal

theorem BRow_idx (s i u v : Nat) (hs : s<Bq) (hi : i<4) (hu : u<3) (hv : v<3) :
    BRows.getD (36*s+9*i+3*u+v) (defaultRow Bq)=BRow s i u v := by
  have h : 36*s+9*i+3*u+v<Bq*36 := by omega
  have h1 : (36*s+9*i+3*u+v)/36=s := by omega
  have h2 : (36*s+9*i+3*u+v)/9%4=i := by omega
  have h3 : (36*s+9*i+3*u+v)/3%3=u := by omega
  have h4 : (36*s+9*i+3*u+v)%3=v := by omega
  simp [BRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h,h1,h2,h3,h4]

end ATGPaperIIIInterpreterCode
#print axioms ATGPaperIIIInterpreterCode.state_bound
#print axioms ATGPaperIIIInterpreterCode.state_decode
#print axioms ATGPaperIIIInterpreterCode.state_encode
#print axioms ATGPaperIIIInterpreterCode.command_legal
#print axioms ATGPaperIIIInterpreterCode.BRow_legal
#print axioms ATGPaperIIIInterpreterCode.BRows_length
#print axioms ATGPaperIIIInterpreterCode.BRows_legal
#print axioms ATGPaperIIIInterpreterCode.fixed_table_valid
#print axioms ATGPaperIIIInterpreterCode.BCode_valid
#print axioms ATGPaperIIIInterpreterCode.BRow_idx
