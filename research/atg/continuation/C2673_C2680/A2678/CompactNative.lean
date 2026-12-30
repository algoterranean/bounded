import DPTransport
namespace ATG.DP2678
open ATG.PaperII

def readVal (w : Word) : V := fun i=>w[i]?.getD false

def wordOf (n : Nat) (a : V) : Word := (List.range n).map a

def down (k i : Nat) : Nat := if i<k then i else i-1

def downLit (k : Nat) (l : Literal) : Literal := ⟨down k l.zeroBasedName,l.positive⟩

def compact (k : Nat) (F : CNF) : CNF := F.map (fun c=>c.map (downLit k))

def expandVal (k : Nat) (b : Word) : V := fun i=>readVal b (down k i)

def paid (F : CNF) (n : Nat) : CNF := if n=0 then F else F++[[⟨n-1,true⟩,⟨n-1,false⟩]]

theorem read_wordOf (n : Nat) (a : V) {i : Nat} (hi:i<n) : readVal (wordOf n a) i=a i := by
  have h : i<(List.range n).length := by simpa using hi
  unfold readVal wordOf
  rw [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem_range]
  rfl

theorem compact_holds (k : Nat) (b : Word) (c : List Literal) :
    holds (expandVal k b) c=holds (readVal b) (c.map (downLit k)) := by
  simp [holds,expandVal,downLit,Function.comp_def]

theorem compact_body (k : Nat) (b : Word) (F : CNF)
    (h : body (readVal b) (compact k F)) : body (expandVal k b) F := by
  intro c hc
  rw [compact_holds]
  exact h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)

theorem actual_body (F : CNF) (b : Word) (hw:b.length=formulaWidth F)
    (h : semanticVerify F b=true) : body (readVal b) F := by
  intro c hc
  obtain ⟨l,hl,hv⟩ := ((Selector.semantic_iff _ _).mp h).2 c hc
  apply List.any_eq_true.mpr
  have hi : l.zeroBasedName<b.length := by rw [hw];exact Selector.literal_lt_width hc hl
  exact ⟨l,hl,by simpa [readVal,litTrue,List.getElem?_eq_getElem hi] using hv⟩

theorem actual_wordOf (F : CNF) (a : V) (h : body a F) :
    semanticVerify F (wordOf (formulaWidth F) a)=true := by
  apply (Selector.semantic_iff _ _).mpr
  refine ⟨by simp [wordOf],?_⟩
  intro c hc
  obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp (h c hc)
  have hi : l.zeroBasedName<formulaWidth F := Selector.literal_lt_width hc hl
  have hw : l.zeroBasedName<(wordOf (formulaWidth F) a).length := by simpa [wordOf] using hi
  refine ⟨l,hl,?_⟩
  have hr := read_wordOf (formulaWidth F) a hi
  simp [readVal,List.getElem?_eq_getElem hw] at hr
  simpa [litTrue,List.getElem?_eq_getElem hw,hr] using hv

/-- Actual native compact reduct, including the paid width marker, lifts to
actual full-width source assignment by a fixed deterministic bit choice. -/
theorem compact_native_lift (k : Nat) (p n u : CNF) (b : Word)
    (hp:noVar k p) (hn:noVar k n) (hu:noVar k u)
    (h : semanticVerify (paid (compact k (elim p n u)) b.length) b=true) :
    semanticVerify (source k p n u)
      (wordOf (formulaWidth (source k p n u)) (upd (expandVal k b) k (pick (expandVal k b) p)))=true := by
  have hh := actual_body _ _ ((Selector.semantic_iff _ _).mp h).1 h
  have hbody : body (readVal b) (compact k (elim p n u)) := by
    intro c hc
    apply hh c
    unfold paid
    split
    · exact hc
    · exact List.mem_append_left _ hc
  exact actual_wordOf _ _ (dp_back k p n u _ hp hn hu (compact_body _ _ _ hbody))

#print axioms read_wordOf
#print axioms compact_holds
#print axioms compact_body
#print axioms actual_body
#print axioms actual_wordOf
#print axioms compact_native_lift
end ATG.DP2678
