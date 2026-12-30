import DecoderGates
import Specialize
namespace ATG.PaperII.ReceiptDecoder2718
open BatchModel CensusSpecialize2702

theorem graph_bounds (n:Nat)(gs:List Gate)(h:legal n gs):
    ∀ c∈graph n gs,∀ l∈c,l.zeroBasedName+1≤n+gs.length := by
  induction gs generalizing n with
  | nil=>simp [graph]
  | cons g gs ih=>
    obtain ⟨ha,hb,ht⟩:=h
    intro c hc l hl
    rcases List.mem_append.mp hc with hr|hr
    · simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl|rfl <;> simp <;> omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl|rfl <;> simp <;> omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl|rfl|rfl <;> simp [neg] <;> omega
    · have hh:=ih (n+1) ht c hr l hl
      simp;omega

def bad (F:CNF)(gs:List Gate)(fail:List Literal):CNF :=
  F++graph (formulaWidth F) gs++[fail]

/-- Actual historical marked witness extension through every legal paid
NAND row, and one genuine falsity clause on evaluated circuit wires. -/
theorem bad_extension (F:CNF)(w:Raw)(gs:List Gate)(fail:List Literal)
    (hw:semanticVerify F w=true)(h:legal w.length gs)
    (bounded:∀ l∈fail,l.zeroBasedName<w.length+gs.length)
    (hf:∃ l∈fail,litTrue (run gs w) l=true):
    val (encodeCNF (bad F gs fail))
      ((run gs w).take (formulaWidth (bad F gs fail))++[true])=true := by
  have he:formulaWidth F=w.length:=((Selector.semantic_iff _ _).1 hw).1.symm
  have hbody:=old_and_graph F w gs hw h
  have hbody':Selector.bodyTrue (bad F gs fail) (run gs w):=by
    unfold bad
    rw [he]
    intro c hc
    rcases List.mem_append.mp hc with ha|ha
    · exact hbody c ha
    · have he:c=fail:=by simpa using ha
      subst c;exact hf
  have hlen:formulaWidth (bad F gs fail)≤(run gs w).length:=by
    rw [run_length]
    apply Selector.width_le
    intro c hc l hl
    unfold bad at hc
    rw [he] at hc
    rcases List.mem_append.mp hc with hh|hh
    · rcases List.mem_append.mp hh with hh|hh
      · have hlt:=Selector.literal_lt_width hh hl
        omega
      · exact graph_bounds w.length gs h _ hh _ hl
    · have he':c=fail:=by simpa using hh
      subst c
      have hlt:=bounded l hl
      omega
  rw [val,Selector.marked_exact]
  exact Selector.restrict_verifies _ _ hlen hbody'

/-- External semantic soundness of the fixed relative certificate checker
is established by the actual gate compiler + ordinary sound ER proof.
Decoder may see the complete receipt, unlike GlobalSafety. -/
def ReceiptTransport (R:Checker)(anchor:Nat→Raw)
    (D:Nat→Raw→Raw→Raw→Raw):Prop :=
  ∀ m F c w,R m F c=true→val F w=true→val (anchor m) (D m F c w)=true

structure Trial where
  roster : List Raw
  pack : Pack
  j : Nat
  witness : Raw

def conflict (R:Checker)(m:Nat)(t:Trial):Bool :=
  validB R m t.roster t.pack &&
  match t.pack.rows[t.j]? with
  | none=>false
  | some r=>!r.bit && val r.raw t.witness

def candidate (D:Nat→Raw→Raw→Raw→Raw)(m:Nat)(t:Trial):Raw :=
  match t.pack.rows[t.j]? with
  | none=>[]
  | some r=>D m (residual (negativeRaws t.pack)) t.pack.receipt
       (liftPack t.pack r.raw t.witness)

theorem candidate_sound (R:Checker)(anchor:Nat→Raw)(D:Nat→Raw→Raw→Raw→Raw)
    (ht:ReceiptTransport R anchor D)(m:Nat)(t:Trial)(h:conflict R m t=true):
    val (anchor m) (candidate D m t)=true := by
  unfold conflict at h
  simp only [Bool.and_eq_true] at h
  have hp:=validB_sound _ _ _ _ h.1
  cases hr:t.pack.rows[t.j]? with
  | none=>simp [hr] at h
  | some r=>
    have hh:=h.2
    simp only [hr,Bool.and_eq_true] at hh
    have hn:r.bit=false:=by simpa using hh.1
    obtain ⟨hR,hV⟩:=negative_conflict _ _ _ _ hp r (List.mem_of_getElem? hr) hn hh.2
    simp only [candidate,hr]
    exact ht _ _ _ _ hR hV

def scan (R:Checker)(D:Nat→Raw→Raw→Raw→Raw)(m:Nat):List Trial→Raw
  | []=>[]
  | t::ts=>if conflict R m t then candidate D m t else scan R D m ts

theorem scan_sound (R:Checker)(anchor:Nat→Raw)(D:Nat→Raw→Raw→Raw→Raw)
    (ht:ReceiptTransport R anchor D)(m:Nat)(ts:List Trial)
    (hm:∃ t∈ts,conflict R m t=true):
    val (anchor m) (scan R D m ts)=true := by
  induction ts with
  | nil=>simp at hm
  | cons a ts ih=>
    by_cases h:conflict R m a=true
    · simpa [scan,h] using candidate_sound _ _ _ ht m a h
    · simp only [scan,h,if_false]
      obtain ⟨t,hm,hc⟩:=hm
      rcases List.mem_cons.mp hm with he|he
      · subst t;contradiction
      · exact ih ⟨t,he,hc⟩

/-- For each fixed polynomial trial generator, the displayed scan is one
ordinary polynomial finder. Apply hard-anchor cutoff only to that finder,
not to arbitrary F or receipt. This is stronger than first-hit safety:
all tested accepted negative rows are eventually safe. -/
theorem local_cutoff (R:Checker)(anchor:Nat→Raw)(D:Nat→Raw→Raw→Raw→Raw)
    (ht:ReceiptTransport R anchor D)(trials:Nat→List Trial)
    (hard:∃ T,∀ m≥T,val (anchor m) (scan R D m (trials m))=false):
    ∃ T,∀ m≥T,∀ t∈trials m,conflict R m t=false := by
  obtain ⟨T,hT⟩:=hard
  refine ⟨T,?_⟩
  intro m hm t hmem
  cases h:conflict R m t
  · rfl
  · have hgood:=scan_sound R anchor D ht m (trials m) ⟨t,hmem,h⟩
    rw [hT m hm] at hgood
    contradiction

#print axioms graph_bounds
#print axioms bad_extension
#print axioms candidate_sound
#print axioms scan_sound
#print axioms local_cutoff
end ATG.PaperII.ReceiptDecoder2718
