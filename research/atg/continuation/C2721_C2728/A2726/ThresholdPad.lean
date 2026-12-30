import PaperII
namespace ATG.PaperII.ThresholdPad2726

def tauClause : List Literal := [⟨0,true⟩,⟨0,false⟩]
def pad (f:CNF)(L:Nat):CNF := f++List.replicate (L+1) tauClause

theorem tauWidth : clauseWidth tauClause=1 := by decide
theorem tauBits : (encodeClause tauClause).length=24 := by decide

theorem fold_tau (m L:Nat):
    (List.replicate (L+1) tauClause).foldl (fun m c=>max m (clauseWidth c)) m=max m 1 := by
  induction L generalizing m with
  | zero=>simp [tauWidth]
  | succ L ih=>rw [List.replicate_succ,List.foldl_cons,ih,tauWidth];omega

theorem pad_width (f:CNF)(L:Nat):formulaWidth (pad f L)=max (formulaWidth f) 1 := by
  simp only [pad,formulaWidth,List.foldl_append]
  exact fold_tau _ _

theorem pad_length (f:CNF)(L:Nat):
    (encodeCNF (pad f L)).length=(encodeCNF f).length+24*(L+1) := by
  have hr:∀ n, ((List.replicate n tauClause).map encodeClause).flatten.length=24*n := by
    intro n
    induction n with
    | zero=>rfl
    | succ n ih=>simp [List.replicate_succ,List.flatten_cons,ih,tauBits,Nat.mul_succ];omega
  simp only [pad,encodeCNF,List.map_append,List.flatten_append,List.length_append,hr]
  simp;omega

/-- Paid threshold is represented by the length of an actual word.
No binary numerical length totality is assumed. -/
def rawPad (p F:Word):Word :=
  encodeCNF (pad ((RawParser.parse F).getD [[]]) p.length)

theorem rawPad_length (p:Word)(f:CNF):
    (rawPad p (encodeCNF f)).length=(encodeCNF f).length+24*(p.length+1) := by
  simp [rawPad,RawParser.parse_complete,pad_length]

theorem rawPad_threshold (p:Word)(f:CNF):
    p.length≤(rawPad p (encodeCNF f)).length := by
  rw [rawPad_length];omega

def lift (w:Word):Word := if w.isEmpty then [false] else w

theorem lift_len (w:Word):(lift w).length=max w.length 1 := by
  cases w <;> simp [lift] <;> omega

theorem lift_prefix (w:Word):∃ t,lift w=w++t := by
  cases w with
  | nil=>exact ⟨[false],rfl⟩
  | cons b w=>exact ⟨[],by simp [lift]⟩

theorem tau_true (w:Word)(h:0<w.length):
    ∃ l∈tauClause,litTrue w l=true := by
  cases w with
  | nil=>simp at h
  | cons b w=>cases b
              · exact ⟨⟨0,false⟩,by simp [tauClause],rfl⟩
              · exact ⟨⟨0,true⟩,by simp [tauClause],rfl⟩

theorem pad_lift (f:CNF)(L:Nat)(w:Word)(h:semanticVerify f w=true):
    semanticVerify (pad f L) (lift w)=true := by
  obtain ⟨hw,hf⟩:= (Selector.semantic_iff _ _).1 h
  apply (Selector.semantic_iff _ _).2
  refine ⟨by rw [pad_width,lift_len,hw],?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hm|hm
  · obtain ⟨l,hl,hv⟩:=hf c hm
    refine ⟨l,hl,?_⟩
    obtain ⟨t,he⟩:=lift_prefix w
    rw [he]
    have hi:l.zeroBasedName<w.length:=by rw [hw];exact Selector.literal_lt_width hm hl
    simpa [litTrue,List.getElem?_append_left hi] using hv
  · have he:c=tauClause:=(List.mem_replicate.mp hm).2
    subst c
    apply tau_true
    rw [lift_len];omega

theorem pad_project (f:CNF)(L:Nat)(w:Word)(h:semanticVerify (pad f L) w=true):
    semanticVerify f (w.take (formulaWidth f))=true := by
  obtain ⟨hw,hf⟩:=(Selector.semantic_iff _ _).1 h
  apply Selector.restrict_verifies
  · rw [hw,pad_width];omega
  · intro c hc;exact hf c (List.mem_append_left _ hc)

theorem rawPad_lift (p:Word)(f:CNF)(w:Word)
    (h:RawParser.verify (encodeCNF f) (w++[true])=true):
    RawParser.verify (rawPad p (encodeCNF f)) (lift w++[true])=true := by
  simp only [rawPad,RawParser.parse_complete,Option.getD_some,Selector.marked_exact] at *
  exact pad_lift _ _ _ h

theorem rawPad_project (p:Word)(f:CNF)(w:Word)
    (h:RawParser.verify (rawPad p (encodeCNF f)) (w++[true])=true):
    RawParser.verify (encodeCNF f) (w.take (formulaWidth f)++[true])=true := by
  simp only [rawPad,RawParser.parse_complete,Option.getD_some,Selector.marked_exact] at *
  exact pad_project _ _ _ h

#print axioms tauWidth
#print axioms tauBits
#print axioms fold_tau
#print axioms pad_width
#print axioms pad_length
#print axioms rawPad_length
#print axioms rawPad_threshold
#print axioms lift_len
#print axioms pad_lift
#print axioms pad_project
#print axioms rawPad_lift
#print axioms rawPad_project
end ATG.PaperII.ThresholdPad2726
