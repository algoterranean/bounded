import Complete
import PaperII
namespace ATG.G2060
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.PaperII
noncomputable section
set_option maxHeartbeats 4000000

def literalIndex (l : Literal) : Nat := 2*l.zeroBasedName+(if l.positive then 1 else 0)
def clauseMask : List Literal→Nat
 | []=>0
 | l::ls=>2^literalIndex l ||| clauseMask ls
def rawMasks (f:CNF) : List Nat := f.map clauseMask

theorem literal_index_div (l:Literal) : literalIndex l/2=l.zeroBasedName := by
 unfold literalIndex;cases l.positive <;> simp <;> omega
theorem literal_index_mod (l:Literal) : literalIndex l%2=(if l.positive then 1 else 0) := by
 unfold literalIndex;cases l.positive <;> simp <;> omega
theorem bit_test (a i:Nat) : B a i=1 ↔ a.testBit i=true := by
 rw [Nat.testBit_eq_decide_div_mod_eq];simp [B]
theorem bit_literal (c:List Literal) (i:Nat) :
 B (clauseMask c) i=1 ↔ ∃ l∈c,literalIndex l=i := by
 rw [bit_test]
 induction c with
 | nil=>simp [clauseMask]
 | cons l ls ih =>
   rw [clauseMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
   constructor
   · rintro (h|⟨q,hq,he⟩)
     · exact ⟨l,by simp,h⟩
     · exact ⟨q,by simp[hq],he⟩
   · rintro ⟨q,hq,he⟩
     rcases List.mem_cons.mp hq with rfl|hq
     · exact Or.inl he
     · exact Or.inr ⟨q,hq,he⟩

def evalClause (a:Nat→Bool) (c:List Literal) : Prop :=
 ∃ l∈c,a l.zeroBasedName=l.positive

theorem mask_sat_exact (c:List Literal) (a:Nat) :
 MaskSat (clauseMask c) a ↔ evalClause a.testBit c := by
 constructor
 · rintro ⟨i,hi,ha⟩
   obtain ⟨l,hl,rfl⟩:=(bit_literal c i).mp hi
   rw [literal_index_div,literal_index_mod] at ha
   refine ⟨l,hl,?_⟩
   cases hp:l.positive
   · have hn: B a l.zeroBasedName≠1:=by simp [hp] at ha;omega
     cases ht:a.testBit l.zeroBasedName
     · rfl
     · exact False.elim (hn ((bit_test ..).mpr ht))
   · apply (bit_test ..).mp
     simpa [hp] using ha
 · rintro ⟨l,hl,h⟩
   refine ⟨literalIndex l,(bit_literal ..).mpr ⟨l,hl,rfl⟩,?_⟩
   rw [literal_index_div,literal_index_mod]
   cases hp:l.positive
   · have ht:a.testBit l.zeroBasedName=false:=h.trans hp
     have hn:B a l.zeroBasedName≠1:=fun he=>Bool.false_ne_true (ht.symm.trans ((bit_test ..).mp he))
     have hb:=B_bit a l.zeroBasedName
     simp [hp];omega
   · simpa [hp] using (bit_test ..).mpr (h.trans hp)

def bitsNat : Word→Nat
 | []=>0
 | b::bs=>(if b then 1 else 0)+2*bitsNat bs

theorem bitsNat_test (bs:Word) (i:Nat) : (bitsNat bs).testBit i=bs.getD i false := by
 induction bs generalizing i with
 | nil=>simp [bitsNat]
 | cons b bs ih =>
   cases i with
   | zero=>cases b <;> simp [bitsNat,Nat.testBit_eq_decide_div_mod_eq]
   | succ i=>
     rw [Nat.testBit_succ]
     have hq : bitsNat (b::bs)/2=bitsNat bs := by
       rw [bitsNat,Nat.add_mul_div_left _ _ (by decide)]
       cases b <;> simp
     rw [hq,ih]
     rfl

def bitWord (n:Nat) (a:Nat→Bool) : Word := (List.range n).map a
theorem bitWord_length (n:Nat) (a:Nat→Bool) : (bitWord n a).length=n := by simp[bitWord]
theorem bitWord_at (n:Nat) (a:Nat→Bool) (i:Nat) (hi:i<n) :
 (bitWord n a).getD i false=a i := by
 rw [List.getD_eq_getElem?_getD]
 unfold bitWord
 rw [List.getElem?_map,List.getElem?_range hi]
 rfl

def packFields (w:Nat) : List Nat→Nat
 | []=>0
 | x::xs=>x+2^w*packFields w xs

theorem pack_div (w x:Nat) (xs:List Nat) (hx:x<2^w) :
 packFields w (x::xs)/2^w=packFields w xs := by
 rw [packFields,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hx,Nat.zero_add]
theorem pack_mod (w x:Nat) (xs:List Nat) (hx:x<2^w) :
 packFields w (x::xs)%2^w=x := by
 rw [packFields,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

theorem pack_slot_exact (w:Nat) (xs:List Nat) (h:∀ x∈xs,x<2^w.size) (i:Nat) (hi:i<xs.length) :
 slot w (packFields w.size xs) i=xs[i] := by
 induction xs generalizing i with
 | nil=>simp at hi
 | cons x xs ih=>
   have hx := h x (by simp)
   have hs : ∀ z∈xs,z<2^w.size := fun z hz=>h z (by simp[hz])
   cases i with
   | zero=>simp only [slot,Nat.mul_zero,Nat.pow_zero,Nat.div_one,List.getElem_cons_zero];exact pack_mod _ _ _ hx
   | succ i=>
     have hil : i<xs.length:=by simpa using hi
     change slot w (packFields w.size (x::xs)) (i+1)=xs[i]
     unfold slot
     rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(w.size*i)) (2^w.size),← Nat.div_div_eq_div_mul,pack_div _ _ _ hx]
     exact ih hs i hil

-- Generic uniform bridge from raw Boolean arrays to exact masks.
theorem litTrue_getD (a:Word) (l:Literal) (h:l.zeroBasedName<a.length) :
 litTrue a l=true ↔ a.getD l.zeroBasedName false=l.positive := by
 unfold litTrue
 rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
 simp

theorem foldMax_ge_init {α:Type} (v:α→Nat) (xs:List α) (k:Nat) :
 k≤xs.foldl (fun m x=>max m (v x)) k := by
 induction xs generalizing k with
 | nil=>exact Nat.le_refl _
 | cons x xs ih=>exact Nat.le_trans (Nat.le_max_left ..) (ih _)
theorem foldMax_ge_mem {α:Type} (v:α→Nat) (xs:List α) (k:Nat) {a:α} (ha:a∈xs) :
 v a≤xs.foldl (fun m x=>max m (v x)) k := by
 induction xs generalizing k with
 | nil=>simp at ha
 | cons x xs ih=>
   rcases List.mem_cons.mp ha with rfl|hh
   · exact Nat.le_trans (Nat.le_max_right ..) (foldMax_ge_init v xs _)
   · exact ih _ hh

theorem literal_lt_width {f:CNF} {c:List Literal} {l:Literal} (hc:c∈f) (hl:l∈c) :
 l.zeroBasedName<formulaWidth f := by
 have h1:l.zeroBasedName+1≤clauseWidth c:=foldMax_ge_mem (fun l:Literal=>l.zeroBasedName+1) c 0 hl
 have h2:clauseWidth c≤formulaWidth f:=foldMax_ge_mem clauseWidth f 0 hc
 omega

theorem semantic_exact (L:NumLaws) (f:CNF) (a:Word) :
 semanticVerify f a=true ↔ a.length=formulaWidth f ∧
 ∀ c∈f,evalCode satCode (a2 (clauseMask c) (bitsNat a))=1 := by
 simp only [semanticVerify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true]
 constructor
 · rintro ⟨hlen,h⟩
   refine ⟨hlen,?_⟩
   intro c hc
   obtain ⟨l,hl,ht⟩:=h c hc
   apply (sat_code_iff L ..).mpr
   apply (mask_sat_exact ..).mpr
   refine ⟨l,hl,?_⟩
   rw [bitsNat_test]
   exact (litTrue_getD _ _ (by rw [hlen];exact literal_lt_width hc hl)).mp ht
 · rintro ⟨hlen,h⟩
   refine ⟨hlen,?_⟩
   intro c hc
   obtain ⟨l,hl,ht⟩:=(mask_sat_exact ..).mp ((sat_code_iff L ..).mp (h c hc))
   refine ⟨l,hl,?_⟩
   rw [bitsNat_test] at ht
   exact (litTrue_getD _ _ (by rw [hlen];exact literal_lt_width hc hl)).mpr ht

theorem raw_verifier_exact (L:NumLaws) (F A:Word) :
 RawParser.verify F A=true ↔ ∃ f:CNF,∃ a:Word,
 RawParser.parse F=some f ∧ RawParser.stripMarker A=some a ∧
 a.length=formulaWidth f ∧ ∀ c∈f,evalCode satCode (a2 (clauseMask c) (bitsNat a))=1 := by
 constructor
 · intro h
   obtain ⟨a,ha,f,hf,hs⟩:=(RawParser.verify_iff F A).mp h
   exact ⟨f,a,(RawParser.parse_iff ..).mpr hf,(RawParser.stripMarker_iff ..).mpr ha,(semantic_exact L ..).mp hs⟩
 · rintro ⟨f,a,hf,ha,h⟩
   exact (RawParser.verify_iff ..).mpr ⟨a,(RawParser.stripMarker_iff ..).mp ha,f,(RawParser.parse_iff ..).mp hf,(semantic_exact L ..).mpr h⟩

theorem clause_word_transport (L:NumLaws) (n:Nat) (c:List Literal) (a:Nat→Bool)
 (h:∀ l∈c,l.zeroBasedName<n) :
 evalCode satCode (a2 (clauseMask c) (bitsNat (bitWord n a)))=1 ↔ evalClause a c := by
 rw [sat_code_iff L,mask_sat_exact]
 constructor
 · rintro ⟨l,hl,he⟩
   exact ⟨l,hl,by rw [bitsNat_test,bitWord_at _ _ _ (h l hl)] at he;exact he⟩
 · rintro ⟨l,hl,he⟩
   exact ⟨l,hl,by rw [bitsNat_test,bitWord_at _ _ _ (h l hl)];exact he⟩

theorem eval_to_semantic (f:CNF) (a:Nat→Bool) (h:∀ c∈f,evalClause a c) :
 semanticVerify f (bitWord (formulaWidth f) a)=true := by
 simp only [semanticVerify,Bool.and_eq_true,beq_iff_eq,bitWord_length,List.all_eq_true,List.any_eq_true]
 refine ⟨True.intro,?_⟩
 intro c hc
 obtain ⟨l,hl,he⟩:=h c hc
 refine ⟨l,hl,?_⟩
 apply (litTrue_getD _ _ (by rw [bitWord_length];exact literal_lt_width hc hl)).mpr
 rw [bitWord_at _ _ _ (literal_lt_width hc hl),he]

theorem semantic_to_eval (L:NumLaws) (f:CNF) (a:Word) (h:semanticVerify f a=true) :
 ∀ c∈f,evalClause (bitsNat a).testBit c := by
 intro c hc
 exact (mask_sat_exact ..).mp ((sat_code_iff L ..).mp (((semantic_exact L ..).mp h).2 c hc))

-- Exactly the three deterministic extension templates used in G2020:
-- copy; signed first-falsity; conjunction of previous prefix-falsity
-- and the negated copied literal; constant zero for unused old variables.
def pos (v:Nat) : Literal := ⟨v,true⟩
def neg (v:Nat) : Literal := ⟨v,false⟩
def negLit (l:Literal) : Literal := ⟨l.zeroBasedName,!l.positive⟩
def litVal (a:Nat→Bool) (l:Literal) : Bool := a l.zeroBasedName == l.positive
inductive Gate where
 | copy (out src:Nat)
 | first (out:Nat) (l:Literal)
 | next (out prev:Nat) (l:Literal)
 | zero (out:Nat)

def Gate.output : Gate→Nat
 | .copy o _ | .first o _ | .next o _ _ | .zero o=>o
def Gate.inputs : Gate→List Nat
 | .copy _ s=>[s]
 | .first _ l=>[l.zeroBasedName]
 | .next _ p l=>[p,l.zeroBasedName]
 | .zero _=>[]
def Gate.value (a:Nat→Bool) : Gate→Bool
 | .copy _ s=>a s
 | .first _ l=>!(litVal a l)
 | .next _ p l=>a p && !(litVal a l)
 | .zero _=>false
def Gate.clauses : Gate→CNF
 | .copy o s=>[[neg o,pos s],[pos o,neg s]]
 | .first o l=>[[neg o,negLit l],[pos o,l]]
 | .next o p l=>[[neg o,negLit l],[neg o,pos p],[pos o,neg p,l]]
 | .zero o=>[[neg o]]

def Gate.assign (g:Gate) (a:Nat→Bool) : Nat→Bool :=
 fun i=>if i=g.output then g.value a else a i

theorem gate_assign_out (g:Gate) (a:Nat→Bool) : g.assign a g.output=g.value a := by simp [Gate.assign]
theorem gate_assign_keep (g:Gate) (a:Nat→Bool) (i:Nat) (h:i≠g.output) :
 g.assign a i=a i := by simp[Gate.assign,h]
theorem gate_clauses_support (g:Gate) (c:List Literal) (l:Literal)
 (hc:c∈g.clauses) (hl:l∈c) : l.zeroBasedName=g.output ∨ l.zeroBasedName∈g.inputs := by
 cases g <;> simp [Gate.clauses,Gate.output,Gate.inputs,pos,neg,negLit] at hc ⊢
 case copy =>
   rcases hc with rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl <;> simp
 case first =>
   rcases hc with rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl <;> simp
 case next =>
   rcases hc with rfl|rfl|rfl <;> simp at hl
   · rcases hl with rfl|rfl <;> simp
   · rcases hl with rfl|rfl <;> simp
   · rcases hl with rfl|rfl|rfl <;> simp
 case zero =>
   subst c
   simp at hl
   subst l
   rfl

theorem gate_clauses_sat (g:Gate) (a:Nat→Bool) (hf:g.output∉g.inputs) :
 ∀ c∈g.clauses,evalClause (g.assign a) c := by
 cases g with
 | copy o s=>
   have hf':s≠o:=by simp [Gate.output,Gate.inputs] at hf;omega
   have ho: (Gate.copy o s).assign a o=a s:=by simp[Gate.assign,Gate.output,Gate.value]
   have hs: (Gate.copy o s).assign a s=a s:=gate_assign_keep _ _ _ hf'
   intro c hc
   simp [Gate.clauses] at hc
   rcases hc with rfl|rfl
   · cases h:a s
     · exact ⟨neg o,by simp,by simp[neg,ho,h]⟩
     · exact ⟨pos s,by simp,by simp[pos,hs,h]⟩
   · cases h:a s
     · exact ⟨neg s,by simp,by simp[neg,hs,h]⟩
     · exact ⟨pos o,by simp,by simp[pos,ho,h]⟩
 | first o l=>
   have hf':l.zeroBasedName≠o:=by simp [Gate.output,Gate.inputs] at hf;omega
   have ho: (Gate.first o l).assign a o= !(litVal a l):=by simp[Gate.assign,Gate.output,Gate.value]
   have hs: (Gate.first o l).assign a l.zeroBasedName=a l.zeroBasedName:=gate_assign_keep _ _ _ hf'
   intro c hc
   simp [Gate.clauses] at hc
   rcases hc with rfl|rfl
   · cases hb:l.positive <;> cases hv:a l.zeroBasedName <;>
       simp [evalClause,neg,negLit,ho,hs,litVal,hb,hv]
   · cases hb:l.positive <;> cases hv:a l.zeroBasedName <;>
       simp [evalClause,pos,ho,hs,litVal,hb,hv]
 | next o p l=>
   simp [Gate.output,Gate.inputs] at hf
   have hp: (Gate.next o p l).assign a p=a p:=gate_assign_keep _ _ _ (Ne.symm hf.1)
   have hs: (Gate.next o p l).assign a l.zeroBasedName=a l.zeroBasedName:=gate_assign_keep _ _ _ (Ne.symm hf.2)
   have ho: (Gate.next o p l).assign a o=(a p && !(litVal a l)):=by simp[Gate.assign,Gate.output,Gate.value]
   intro c hc
   simp [Gate.clauses] at hc
   rcases hc with rfl|rfl|rfl <;>
       cases hb:l.positive <;> cases hv:a l.zeroBasedName <;> cases h:a p <;>
       simp [evalClause,neg,pos,negLit,ho,hp,hs,litVal,hb,hv,h]
 | zero o=>
   intro c hc
   simp [Gate.clauses] at hc
   subst c
   exact ⟨neg o,by simp,by simp[neg,Gate.assign,Gate.output,Gate.value]⟩

def defs : List Gate→CNF
 | []=>[]
 | g::gs=>g.clauses++defs gs

-- Ordered freshness: the written variable is not in the old live domain;
-- all inputs are already live. No assumption about semantic satisfiability.
def legalFrom : List Nat→List Gate→Prop
 | _,[]=>True
 | live,g::gs=>g.output∉live ∧ (∀ i∈g.inputs,i∈live) ∧ legalFrom (g.output::live) gs

def extend : List Gate→(Nat→Bool)→(Nat→Bool)
 | [],a=>a
 | g::gs,a=>extend gs (g.assign a)

theorem extend_keeps (live:List Nat) (gs:List Gate) (a:Nat→Bool) (hg:legalFrom live gs) :
 ∀ i∈live,extend gs a i=a i := by
 induction gs generalizing live a with
 | nil=>simp[extend]
 | cons g gs ih=>
   intro i hi
   obtain ⟨hf,_,hrest⟩:=hg
   have hne:i≠g.output:=fun h=>hf (h ▸ hi)
   rw [extend,ih (g.output::live) (g.assign a) hrest i (by simp[hi]),gate_assign_keep _ _ _ hne]

theorem extend_defs_sat (live:List Nat) (gs:List Gate) (a:Nat→Bool) (hg:legalFrom live gs) :
 ∀ c∈defs gs,evalClause (extend gs a) c := by
 induction gs generalizing live a with
 | nil=>simp[defs]
 | cons g gs ih=>
   obtain ⟨hf,hin,hrest⟩:=hg
   intro c hc
   rcases List.mem_append.mp (show c∈g.clauses++defs gs from hc) with hc|hc
   · have hdis:g.output∉g.inputs:=fun he=>hf (hin _ he)
     obtain ⟨l,hl,he⟩:=gate_clauses_sat g a hdis c hc
     have hmem:l.zeroBasedName∈g.output::live:=by
       rcases gate_clauses_support g c l hc hl with ho|hi
       · simp [ho]
       · simp[hin _ hi]
     exact ⟨l,hl,by rw [extend,extend_keeps _ _ _ hrest _ hmem];exact he⟩
   · exact ih (g.output::live) (g.assign a) hrest c hc

def Supported (f:CNF) (live:List Nat) : Prop :=
 ∀ c∈f,∀ l∈c,l.zeroBasedName∈live
def Satisfied (f:CNF) (a:Nat→Bool) : Prop := ∀ c∈f,evalClause a c

theorem extend_base_sat (live:List Nat) (gs:List Gate) (a:Nat→Bool) (f:CNF)
 (hg:legalFrom live gs) (hf:Supported f live) (ha:Satisfied f a) :
 Satisfied (f++defs gs) (extend gs a) := by
 intro c hc
 rcases List.mem_append.mp hc with hc|hc
 · obtain ⟨l,hl,he⟩:=ha c hc
   exact ⟨l,hl,by rw [extend_keeps _ _ _ hg _ (hf c hc l hl)];exact he⟩
 · exact extend_defs_sat _ _ _ hg c hc


def shiftLit (off:Nat) (l:Literal) : Literal := ⟨off+l.zeroBasedName,l.positive⟩
def shiftCNF (off:Nat) (f:CNF) : CNF := f.map (fun c=>c.map (shiftLit off))
def loadAssignment (off:Nat) (a:Word) : Nat→Bool :=
 fun i=>if off≤i then (bitsNat a).testBit (i-off) else false

theorem loaded_shift (off:Nat) (a:Word) (i:Nat) :
 loadAssignment off a (off+i)=(bitsNat a).testBit i := by
 simp [loadAssignment]

theorem shift_sat_iff (off:Nat) (f:CNF) (a:Nat→Bool) :
 Satisfied (shiftCNF off f) a ↔ Satisfied f (fun i=>a (off+i)) := by
 constructor
 · intro h c hc
   obtain ⟨l,hl,he⟩:=h (c.map (shiftLit off)) (List.mem_map.mpr ⟨c,hc,rfl⟩)
   obtain ⟨l0,hl0,rfl⟩:=List.mem_map.mp hl
   exact ⟨l0,hl0,he⟩
 · intro h c hc
   obtain ⟨c0,hc0,rfl⟩:=List.mem_map.mp hc
   obtain ⟨l,hl,he⟩:=h c0 hc0
   exact ⟨shiftLit off l,List.mem_map.mpr ⟨l,hl,rfl⟩,he⟩

theorem load_sat (L:NumLaws) (off:Nat) (f:CNF) (a:Word) (h:semanticVerify f a=true) :
 Satisfied (shiftCNF off f) (loadAssignment off a) := by
 apply (shift_sat_iff ..).mpr
 intro c hc
 obtain ⟨l,hl,he⟩:=semantic_to_eval L f a h c hc
 exact ⟨l,hl,by simpa only [loaded_shift] using he⟩

def goalFields : List Nat→CNF→List Nat
 | j::js,c::cs=>j::clauseMask c::goalFields js cs
 | _,_=>[]

theorem goal_fields_length (js:List Nat) (cs:CNF) (h:js.length=cs.length) :
 (goalFields js cs).length=2*cs.length := by
 induction cs generalizing js with
 | nil=>cases js <;> simp [goalFields]
 | cons c cs ih=>
   cases js with
   | nil=>simp at h
   | cons j js =>
     have h' : js.length=cs.length:=by simpa using h
     simp [goalFields,ih _ h']
     omega

theorem goal_field_mask (js:List Nat) (cs:CNF) (h:js.length=cs.length) (i:Nat) (hi:i<cs.length) :
 ∃ hk:2*i+1<(goalFields js cs).length,(goalFields js cs)[2*i+1]=clauseMask cs[i] := by
 induction cs generalizing js i with
 | nil=>simp at hi
 | cons c cs ih=>
   cases js with
   | nil=>simp at h
   | cons j js=>
     have h' : js.length=cs.length:=by simpa using h
     cases i with
     | zero=>exact ⟨by simp[goalFields],rfl⟩
     | succ i=>
       have hi':i<cs.length:=by simpa using hi
       obtain ⟨hk,he⟩:=ih js h' i hi'
       refine ⟨by simp[goalFields];omega,?_⟩
       have e:2*(i+1)+1=(2*i+1)+2:=by omega
       -- eliminate the two actual packed fields at the head
       simpa only [e,goalFields,List.getElem_cons_succ,Nat.add_succ,Nat.add_zero] using he

theorem base_pack_sat (L:NumLaws) (w bc n:Nat) (fs:CNF) (a:Nat→Bool)
 (hc:bc.size=fs.length) (hd:∀ x∈rawMasks fs,x<2^w.size)
 (hs:∀ c∈fs,∀ l∈c,l.zeroBasedName<n) (ha:Satisfied fs a) :
 ∀ i<bc.size,evalCode satCode (a2 (slot w (packFields w.size (rawMasks fs)) i)
 (bitsNat (bitWord n a)))=1 := by
 intro i hi
 have hil:i<fs.length:=by omega
 have him:i<(rawMasks fs).length:=by simpa[rawMasks] using hil
 rw [pack_slot_exact w _ hd i him]
 change evalCode satCode (a2 ((fs.map clauseMask)[i]) (bitsNat (bitWord n a)))=1
 rw [List.getElem_map]
 have hm:fs[i]∈fs:=List.getElem_mem hil
 exact (clause_word_transport L n fs[i] a (hs _ hm)).mpr (ha _ hm)

theorem receipt_sat_transport (L:NumLaws) (w bc lc gc rows n cap:Nat)
 (fs ks:CNF) (js:List Nat) (a:Nat→Bool)
 (hb:bc.size=fs.length) (hg:gc.size=ks.length) (hj:js.length=ks.length)
 (hbd:∀ x∈rawMasks fs,x<2^w.size) (hgd:∀ x∈goalFields js ks,x<2^w.size)
 (hbase:∀ c∈fs,∀ l∈c,l.zeroBasedName<n)
 (hgoal:∀ c∈ks,∀ l∈c,l.zeroBasedName<n)
 (hproof:evalCode proofCode (a6 lc w (packFields w.size (rawMasks fs)) bc rows cap)=1)
 (hgoals:evalCode goalCode (a5 gc w rows lc (packFields w.size (goalFields js ks)))=1)
 (ha:Satisfied fs a) : Satisfied ks a := by
 have hsat:=accepted_goals_sound L lc w (packFields w.size (rawMasks fs)) bc rows cap gc
     (packFields w.size (goalFields js ks)) (bitsNat (bitWord n a)) hproof hgoals
     (base_pack_sat L w bc n fs a hb hbd hbase ha)
 intro c hc
 obtain ⟨i,hi,he⟩:=List.getElem_of_mem hc
 have hic:i<gc.size:=by omega
 obtain ⟨hk,hm⟩:=goal_field_mask js ks hj i hi
 have hp:=hsat i hic
 rw [pack_slot_exact w _ hgd (2*i+1) hk,hm,he] at hp
 exact (clause_word_transport L n c a (hgoal c hc)).mp hp

-- Raw F and K are parsed exactly. Source/target variable namespaces may
-- be disjoint in either direction as in G2020. The base and goal masks
-- are *constructed* from those parsed clauses and the exact gate list,
-- not unconstrained auxiliary input tables.
theorem raw_receipt_transport (L:NumLaws) (F K A:Word) (f k:CNF) (a:Word)
 (inOff outOff:Nat) (live:List Nat) (gates:List Gate) (js:List Nat)
 (w bc lc gc rows n cap:Nat)
 (hf:RawParser.parse F=some f) (hk:RawParser.parse K=some k)
 (ha:RawParser.stripMarker A=some a) (hval:RawParser.verify F A=true)
 (hlegal:legalFrom live gates) (hsupp:Supported (shiftCNF inOff f) live)
 (hbc:bc.size=(shiftCNF inOff f++defs gates).length)
 (hgc:gc.size=(shiftCNF outOff k).length) (hjs:js.length=(shiftCNF outOff k).length)
 (hbd:∀ x∈rawMasks (shiftCNF inOff f++defs gates),x<2^w.size)
 (hgd:∀ x∈goalFields js (shiftCNF outOff k),x<2^w.size)
 (hb:∀ c∈(shiftCNF inOff f++defs gates),∀ l∈c,l.zeroBasedName<n)
 (hg:∀ c∈shiftCNF outOff k,∀ l∈c,l.zeroBasedName<n)
 (hproof:evalCode proofCode (a6 lc w (packFields w.size (rawMasks (shiftCNF inOff f++defs gates))) bc rows cap)=1)
 (hgoals:evalCode goalCode (a5 gc w rows lc (packFields w.size (goalFields js (shiftCNF outOff k))))=1) :
 RawParser.verify K (bitWord (formulaWidth k) (fun i=>extend gates (loadAssignment inOff a) (outOff+i))++[true])=true := by
 have hsem:semanticVerify f a=true:=by simpa[RawParser.verify,hf,ha] using hval
 let a' := extend gates (loadAssignment inOff a)
 have hbSat:Satisfied (shiftCNF inOff f++defs gates) a' :=
   extend_base_sat live gates _ _ hlegal hsupp (load_sat L inOff f a hsem)
 have hgSat:Satisfied (shiftCNF outOff k) a' :=
   receipt_sat_transport L w bc lc gc rows n cap _ _ js a' hbc hgc hjs hbd hgd hb hg hproof hgoals hbSat
 have hsem':semanticVerify k (bitWord (formulaWidth k) (fun i=>a' (outOff+i)))=true :=
   eval_to_semantic k _ ((shift_sat_iff ..).mp hgSat)
 unfold RawParser.verify
 rw [hk,(RawParser.stripMarker_iff ..).mpr rfl]
 exact hsem'


def checkLegal : List Nat→List Gate→Bool
 | _,[]=>true
 | live,g::gs=>!live.contains g.output && g.inputs.all (fun i=>live.contains i) &&
   checkLegal (g.output::live) gs
def checkSupported (f:CNF) (live:List Nat) : Bool :=
 f.all (fun c=>c.all (fun l=>live.contains l.zeroBasedName))

theorem legal_check_exact (live:List Nat) (gs:List Gate) :
 checkLegal live gs=true ↔ legalFrom live gs := by
 induction gs generalizing live with
 | nil=>simp [legalFrom,checkLegal]
 | cons g gs ih=>
   simp [checkLegal,legalFrom,ih,and_assoc]

theorem supported_check_exact (f:CNF) (live:List Nat) :
 checkSupported f live=true ↔ Supported f live := by
 simp [checkSupported,Supported,List.all_eq_true]

-- Sequential actual forward gates: prove freshness/support for every
-- gate list with the specified numeric ordered outputs and older inputs.
def PrefixLive (live:List Nat) (b:Nat) : Prop := ∀ i,i∈live↔i<b
theorem prefix_extend (live:List Nat) (b:Nat) (h:PrefixLive live b) :
 PrefixLive (b::live) (b+1) := by
 intro i
 rw [List.mem_cons,h]
 omega

theorem ordered_gate_legal (live:List Nat) (b:Nat) (gs:List Gate)
 (hl:PrefixLive live b)
 (hg:∀ i (hi:i<gs.length),gs[i].output=b+i ∧
        ∀ j∈gs[i].inputs,j<b+i) : legalFrom live gs := by
 induction gs generalizing live b with
 | nil=>trivial
 | cons g gs ih=>
   have h0:=hg 0 (by simp)
   change g.output=b ∧ (∀ j∈g.inputs,j<b) at h0
   refine ⟨fun h=>by have hh: g.output<b:=(hl _).mp h;omega,
      fun j hj=>(hl _).mpr (h0.2 j hj),?_⟩
   rw [h0.1]
   apply ih _ (b+1) (prefix_extend _ _ hl)
   intro i hi
   have hnext:=hg (i+1) (by simpa using hi)
   change gs[i].output=b+(i+1) ∧ (∀ j∈gs[i].inputs,j<b+(i+1)) at hnext
   simpa only [Nat.add_assoc,Nat.add_comm i 1] using hnext

-- Exact D2010/G2020 copy gate list in occurrence order.
def copyPlan (width first:Nat) : List Literal→List Gate
 | []=>[]
 | l::ls=>Gate.copy first l.zeroBasedName::copyPlan width (first+1) ls

theorem copyPlan_length (n start:Nat) (ls:List Literal) :
 (copyPlan n start ls).length=ls.length := by
 induction ls generalizing start with
 | nil=>rfl
 | cons l ls ih=>simp[copyPlan,ih]

theorem copyPlan_order (n start:Nat) (ls:List Literal) (hstart:n≤start)
 (h:∀ l∈ls,l.zeroBasedName<n) :
 ∀ i (hi:i<(copyPlan n start ls).length),
 (copyPlan n start ls)[i].output=start+i ∧
 ∀ j∈(copyPlan n start ls)[i].inputs,j<start+i := by
 induction ls generalizing start with
 | nil=>simp[copyPlan]
 | cons l ls ih=>
   intro i hi
   cases i with
   | zero=>
     change start=start+0 ∧ (∀ j∈[l.zeroBasedName],j<start+0)
     refine ⟨rfl,?_⟩
     intro j hj
     simp at hj
     subst j
     exact Nat.lt_of_lt_of_le (h l (by simp)) hstart
   | succ i=>
     have hi':i<(copyPlan n (start+1) ls).length:=by simpa[copyPlan] using hi
     have h' := ih (start+1) (by omega) (fun l hl=>h l (by simp[hl])) i hi'
     change (copyPlan n (start+1) ls)[i].output=start+(i+1) ∧
       (∀ j∈(copyPlan n (start+1) ls)[i].inputs,j<start+(i+1))
     simpa only [Nat.add_assoc,Nat.add_comm i 1] using h'

theorem copyPlan_legal (n:Nat) (ls:List Literal) (h:∀ l∈ls,l.zeroBasedName<n) :
 legalFrom (List.range n) (copyPlan n n ls) := by
 apply ordered_gate_legal _ n
 · simp [PrefixLive]
 · exact copyPlan_order n n ls (Nat.le_refl _) h

#print axioms literal_index_div
#print axioms literal_index_mod
#print axioms bit_test
#print axioms bit_literal
#print axioms mask_sat_exact
#print axioms bitsNat_test
#print axioms bitWord_length
#print axioms bitWord_at
#print axioms pack_div
#print axioms pack_mod
#print axioms pack_slot_exact
#print axioms litTrue_getD
#print axioms foldMax_ge_init
#print axioms foldMax_ge_mem
#print axioms literal_lt_width
#print axioms semantic_exact
#print axioms raw_verifier_exact
#print axioms clause_word_transport
#print axioms eval_to_semantic
#print axioms semantic_to_eval
#print axioms gate_assign_out
#print axioms gate_assign_keep
#print axioms gate_clauses_support
#print axioms gate_clauses_sat
#print axioms extend_keeps
#print axioms extend_defs_sat
#print axioms extend_base_sat
#print axioms loaded_shift
#print axioms shift_sat_iff
#print axioms load_sat
#print axioms goal_fields_length
#print axioms goal_field_mask
#print axioms base_pack_sat
#print axioms receipt_sat_transport
#print axioms raw_receipt_transport
#print axioms legal_check_exact
#print axioms supported_check_exact
#print axioms prefix_extend
#print axioms ordered_gate_legal
#print axioms copyPlan_length
#print axioms copyPlan_order
#print axioms copyPlan_legal
end
end ATG.G2060
