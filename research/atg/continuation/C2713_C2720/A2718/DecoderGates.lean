import BatchCoverage
namespace ATG.PaperII.ReceiptDecoder2718
open BatchModel
def neg (l:Literal):Literal := ⟨l.zeroBasedName,!l.positive⟩
structure Gate where
  a : Literal
  b : Literal

def row (z:Nat)(g:Gate):CNF :=
  [[⟨z,true⟩,g.a],[⟨z,true⟩,g.b],[⟨z,false⟩,neg g.a,neg g.b]]

def evalGate (w:Raw)(g:Gate):Bool := !(litTrue w g.a && litTrue w g.b)
def run : List Gate→Raw→Raw
  | [],w=>w
  | g::gs,w=>run gs (w++[evalGate w g])

def graph : Nat→List Gate→CNF
  | _,[]=>[]
  | n,g::gs=>row n g ++ graph (n+1) gs

def legal : Nat→List Gate→Prop
  | _,[]=>True
  | n,g::gs=>g.a.zeroBasedName<n ∧ g.b.zeroBasedName<n ∧ legal (n+1) gs

theorem lit_append (w t:Raw)(l:Literal)(h:l.zeroBasedName<w.length):
    litTrue (w++t) l=litTrue w l := by
  simp [litTrue,List.getElem?_append_left h]

theorem lit_neg (w:Raw)(l:Literal)(h:l.zeroBasedName<w.length):
    litTrue w (neg l)=!litTrue w l := by
  cases l with
  | mk i b=>
    change i<w.length at h
    simp only [litTrue,neg,List.getElem?_eq_getElem h]
    cases b <;> cases w[i] <;> decide

theorem row_exact (w:Raw)(g:Gate)(ha:g.a.zeroBasedName<w.length)(hb:g.b.zeroBasedName<w.length):
    Selector.bodyTrue (row w.length g) (w++[evalGate w g]) := by
  have ha' := lit_append w [evalGate w g] g.a ha
  have hb' := lit_append w [evalGate w g] g.b hb
  have hna:=lit_neg (w++[evalGate w g]) g.a (by simp;omega)
  have hnb:=lit_neg (w++[evalGate w g]) g.b (by simp;omega)
  have hz : litTrue (w++[evalGate w g]) ⟨w.length,true⟩=evalGate w g := by
    simp [litTrue]
  have hnz : litTrue (w++[evalGate w g]) ⟨w.length,false⟩= !(evalGate w g) := by
    simp [litTrue]
  simp only [Selector.bodyTrue,row,List.mem_cons,List.not_mem_nil,or_false]
  intro c hc
  rcases hc with rfl|rfl|rfl
  · cases h:litTrue w g.a
    · exact ⟨⟨w.length,true⟩,by simp,by rw [hz];simp [evalGate,h]⟩
    · exact ⟨g.a,by simp,ha'.trans h⟩
  · cases h:litTrue w g.b
    · exact ⟨⟨w.length,true⟩,by simp,by rw [hz];simp [evalGate,h]⟩
    · exact ⟨g.b,by simp,hb'.trans h⟩
  · cases h:litTrue w g.a
    · exact ⟨neg g.a,by simp,by rw [hna,ha',h];rfl⟩
    · cases h2:litTrue w g.b
      · exact ⟨neg g.b,by simp,by rw [hnb,hb',h2];rfl⟩
      · exact ⟨⟨w.length,false⟩,by simp,by rw [hnz];simp [evalGate,h,h2]⟩

theorem run_has_prefix (gs:List Gate)(w:Raw):∃ t,run gs w=w++t := by
  induction gs generalizing w with
  | nil=>exact ⟨[],by simp [run]⟩
  | cons g gs ih=>
    obtain ⟨t,h⟩:=ih (w++[evalGate w g])
    exact ⟨[evalGate w g]++t,by simpa [run,List.append_assoc] using h⟩

theorem run_length (gs:List Gate)(w:Raw):(run gs w).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil=>simp [run]
  | cons g gs ih=>simp [run,ih];omega

theorem preserve_body (f:CNF)(w t:Raw)(hw:formulaWidth f≤w.length)
    (h:Selector.bodyTrue f w):Selector.bodyTrue f (w++t) := by
  intro c hc
  obtain ⟨l,hl,hv⟩:=h c hc
  exact ⟨l,hl,(lit_append _ _ _ (by have := Selector.literal_lt_width hc hl;omega)).trans hv⟩

theorem row_preserve (w t:Raw)(g:Gate)(ha:g.a.zeroBasedName<w.length)(hb:g.b.zeroBasedName<w.length):
    Selector.bodyTrue (row w.length g) ((w++[evalGate w g])++t) := by
  have h:=row_exact w g ha hb
  intro c hc
  obtain ⟨l,hl,hv⟩:=h c hc
  have hidx:l.zeroBasedName<(w++[evalGate w g]).length := by
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl|rfl <;> simp_all <;> omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl|rfl <;> simp_all <;> omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl|rfl|rfl <;> simp [neg] <;> omega

  exact ⟨l,hl,(lit_append _ _ _ hidx).trans hv⟩

theorem graph_run (gs:List Gate)(w:Raw)(hl:legal w.length gs):
    Selector.bodyTrue (graph w.length gs) (run gs w) := by
  induction gs generalizing w with
  | nil=>simp [graph,Selector.bodyTrue]
  | cons g gs ih=>
    obtain ⟨ha,hb,ht⟩:=hl
    let w1:=w++[evalGate w g]
    have hlen:w1.length=w.length+1:=by simp [w1]
    have ht':legal w1.length gs:=by rwa [hlen]
    have htail:=ih w1 ht'
    have ⟨t,he⟩:=run_has_prefix gs w1
    have hrow:=row_preserve w t g ha hb
    change Selector.bodyTrue (row w.length g ++ graph (w.length+1) gs) (run gs w1)
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · rw [he];exact hrow c h
    · rw [hlen] at htail;exact htail c h

theorem old_and_graph (F:CNF)(w:Raw)(gs:List Gate)(h:semanticVerify F w=true)
    (hl:legal w.length gs):
    Selector.bodyTrue (F++graph w.length gs) (run gs w) := by
  have hw:formulaWidth F=w.length := ((Selector.semantic_iff _ _).1 h).1.symm
  obtain ⟨t,he⟩:=run_has_prefix gs w
  have hold:=preserve_body F w t (by omega) ((Selector.semantic_iff _ _).1 h).2
  have hg:=graph_run gs w hl
  intro c hc
  rcases List.mem_append.mp hc with h|h
  · rw [he];exact hold c h
  · exact hg c h

#print axioms lit_append
#print axioms lit_neg
#print axioms row_exact
#print axioms run_has_prefix
#print axioms run_length
#print axioms preserve_body
#print axioms row_preserve
#print axioms graph_run
#print axioms old_and_graph
end ATG.PaperII.ReceiptDecoder2718
