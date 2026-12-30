import LocalProof3113
namespace WideProof3121
open ATG.PaperII LocalProof3113

def declaration (m:Nat) : CNF := [[⟨m-1,true⟩,⟨m-1,false⟩]]
def retained (m:Nat)(F:CNF) : CNF := declaration m ++ F
def countHeaders (n:Nat) : CNF := List.replicate n (H (some false)) ++ [H (some true)]
def counted (m:Nat)(F:CNF) : CNF := declaration m ++ countHeaders F.length ++ F

theorem retained_width (m:Nat)(h:2≤m)(F:CNF)(hf:formulaWidth F≤m) :
    formulaWidth (retained m F)=m := by
  apply Nat.le_antisymm
  · apply Selector.width_le
    intro cl hc l hl
    rcases List.mem_append.mp hc with hc|hc
    · simp [declaration] at hc;subst cl
      simp at hl;rcases hl with rfl|rfl <;> simp <;> omega
    · have := Selector.literal_lt_width hc hl;omega
  · have hc : [⟨m-1,true⟩,⟨m-1,false⟩]∈retained m F := by simp [retained,declaration]
    have ht:=Selector.literal_lt_width hc (show (⟨m-1,true⟩:Literal)∈[⟨m-1,true⟩,⟨m-1,false⟩] by simp)
    simp at ht;omega

theorem counted_width (m:Nat)(h:2≤m)(F:CNF)(hf:formulaWidth F≤m) :
    formulaWidth (counted m F)=m := by
  apply Nat.le_antisymm
  · apply Selector.width_le
    intro cl hc l hl
    simp only [counted,List.mem_append] at hc
    rcases hc with (hc|hc)|hc
    · simp [declaration] at hc;subst cl
      simp at hl;rcases hl with rfl|rfl <;> simp <;> omega
    · simp only [countHeaders,List.mem_append,List.mem_singleton] at hc
      rcases hc with hc|rfl
      · obtain ⟨_,he⟩ := List.mem_replicate.mp hc
        subst cl;simp [H] at hl;rcases hl with rfl|rfl <;> simp <;> omega
      · simp [H] at hl;rcases hl with rfl|rfl <;> simp <;> omega
    · have := Selector.literal_lt_width hc hl;omega
  · have hc : [⟨m-1,true⟩,⟨m-1,false⟩]∈counted m F := by simp [counted,declaration]
    have ht:=Selector.literal_lt_width hc (show (⟨m-1,true⟩:Literal)∈[⟨m-1,true⟩,⟨m-1,false⟩] by simp)
    simp at ht;omega

theorem counted_iff (m:Nat)(h:2≤m)(F:CNF)(hf:formulaWidth F≤m)(a:Word) :
    semanticVerify (counted m F) a=true ↔ semanticVerify (retained m F) a=true := by
  constructor
  · intro ha
    obtain ⟨hlen,hbody⟩ := (Selector.semantic_iff _ _).mp ha
    apply (Selector.semantic_iff _ _).mpr
    constructor
    · rwa [counted_width m h F hf,←retained_width m h F hf] at hlen
    · intro cl hc
      rcases List.mem_append.mp hc with hc|hc
      · exact hbody cl (by simp [counted,hc])
      · exact hbody cl (by simp [counted,hc])
  · intro ha
    obtain ⟨hlen,hbody⟩ := (Selector.semantic_iff _ _).mp ha
    apply (Selector.semantic_iff _ _).mpr
    constructor
    · rwa [retained_width m h F hf,←counted_width m h F hf] at hlen
    · intro cl hc
      simp only [counted,List.mem_append] at hc
      rcases hc with (hc|hc)|hc
      · exact hbody cl (by simp [retained,hc])
      · have h0:0<a.length := by rw [hlen,retained_width m h F hf];omega
        simp only [countHeaders,List.mem_append,List.mem_singleton] at hc
        rcases hc with hc|rfl
        · obtain ⟨_,he⟩ := List.mem_replicate.mp hc
          subst cl;exact header_valid a h0 _
        · exact header_valid a h0 _
      · exact hbody cl (by simp [retained,hc])

theorem wide_lift (m:Nat)(h:2≤m)(F:CNF)(hf:formulaWidth F≤m)(a:Word)
    (ha:semanticVerify (retained m F) a=true)
    (ts:List (Option Bool × ChainAlias3105.Table))(hc:Valid .unknown ts) :
    semanticVerify (framed (counted m F) ts) (lift a ts)=true ∧
    (lift a ts).take m=a := by
  have hb := (counted_iff m h F hf a).2 ha
  have hd : 2≤formulaWidth (counted m F) := by rw [counted_width m h F hf];exact h
  have he := framed_lift _ hd a hb .unknown (by trivial) ts hc
  simpa [counted_width m h F hf] using he

theorem wide_project (m:Nat)(h:2≤m)(F:CNF)(hf:formulaWidth F≤m)
    (ts:List (Option Bool × ChainAlias3105.Table))(w:Word)
    (hv:semanticVerify (framed (counted m F) ts) w=true) :
    semanticVerify (retained m F) (w.take m)=true := by
  have hd : 2≤formulaWidth (counted m F) := by rw [counted_width m h F hf];exact h
  have hb := framed_project _ hd ts w hv
  rw [counted_width m h F hf] at hb
  exact (counted_iff m h F hf _).1 hb

theorem wide_marked (m:Nat)(h:2≤m)(F:CNF)(hf:formulaWidth F≤m)
    (ts:List (Option Bool × ChainAlias3105.Table))(hc:Valid .unknown ts) :
    (∃ w,markedVerifierGraph (encodeCNF (framed (counted m F) ts)) w)↔
    (∃ w,markedVerifierGraph (encodeCNF (retained m F)) w) := by
  constructor
  · rintro ⟨w,a,ha,k,hk,hv⟩
    have he:=RawParser.formula_encoding_injective hk;subst k
    exact ⟨a.take m++[true],a.take m,rfl,retained m F,rfl,wide_project m h F hf ts a hv⟩
  · rintro ⟨w,a,ha,k,hk,hv⟩
    have he:=RawParser.formula_encoding_injective hk;subst k
    exact ⟨lift a ts++[true],lift a ts,rfl,framed (counted m F) ts,rfl,(wide_lift m h F hf a hv ts hc).1⟩

#print axioms retained_width
#print axioms counted_width
#print axioms counted_iff
#print axioms wide_lift
#print axioms wide_project
#print axioms wide_marked
end WideProof3121
