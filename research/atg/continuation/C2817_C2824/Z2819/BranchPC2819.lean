import PaperIOrdinaryRawSemantic

namespace Z2819
open ATG.PaperII

-- Literal restriction by a partial Boolean assignment, preserving
-- original variable names and leaving the actual native parser intact.
def fixedHit (σ:Nat→Option Bool)(l:Literal):Bool:=
  σ l.zeroBasedName == some l.positive
def isFree (σ:Nat→Option Bool)(l:Literal):Bool:=
  (σ l.zeroBasedName).isNone

def restrictCNF (σ:Nat→Option Bool)(f:CNF):CNF:=
  (f.filter (fun c=> !(c.any (fixedHit σ)))).map (fun c=>c.filter (isFree σ))

theorem restrict_lit_mem (σ:Nat→Option Bool){f:CNF}{c:List Literal}{l:Literal}
    (hc:c∈restrictCNF σ f)(hl:l∈c):
    ∃d∈f,l∈d:=by
  obtain ⟨d,hd,he⟩:=List.mem_map.mp hc
  exact ⟨d,(List.mem_filter.mp hd).1,(List.mem_filter.mp (he.symm ▸ hl)).1⟩

theorem restrict_width (σ:Nat→Option Bool)(f:CNF):
    formulaWidth (restrictCNF σ f)≤formulaWidth f:=by
  apply (PaperI.OrdinaryRawSemantic.formula_width_le _ _).mpr
  intro c hc l hl
  obtain ⟨d,hd,hld⟩:=restrict_lit_mem σ hc hl
  exact Nat.succ_le_of_lt (ATG.PaperII.Selector.literal_lt_width hd hld)

theorem litTrue_take (a:Word)(l:Literal)(n:Nat)(h:l.zeroBasedName<n):
    litTrue (a.take n) l=litTrue a l:=by
  unfold litTrue
  rw [List.getElem?_take]
  simp [h]

theorem restrict_semantic (σ:Nat→Option Bool)(f:CNF)(a:Word)
    (h:semanticVerify f a=true)
    (agree:∀ c∈f,∀ l∈c,∀ b,σ l.zeroBasedName=some b→a[l.zeroBasedName]?=some b):
    semanticVerify (restrictCNF σ f) (a.take (formulaWidth (restrictCNF σ f)))=true:=by
  simp only [semanticVerify,Bool.and_eq_true,beq_iff_eq] at h ⊢
  refine ⟨?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left (by rw [h.1];exact restrict_width σ f)]
  · apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨d,hd,he⟩:=List.mem_map.mp hc
    have hdf: d∈f :=(List.mem_filter.mp hd).1
    have hno: d.any (fixedHit σ)=false :=by
      have ht:Bool.not (d.any (fixedHit σ))=true:=(List.mem_filter.mp hd).2
      cases hval:d.any (fixedHit σ) <;> simp_all
    obtain ⟨l,hl,ht⟩:=List.any_eq_true.mp (List.all_eq_true.mp h.2 d hdf)
    have hf:isFree σ l=true:=by
      unfold isFree
      cases hs:σ l.zeroBasedName with
      | none=>rfl
      | some b=>
        have ha:=agree d hdf l hl b hs
        unfold litTrue at ht
        rw [ha] at ht
        have hb:b=l.positive:=beq_iff_eq.mp ht
        have hh:d.any (fixedHit σ)=true:=List.any_eq_true.mpr
          ⟨l,hl,by simp [fixedHit,hs,hb]⟩
        rw [hno] at hh
        contradiction
    have hlc:l∈c:=he ▸ (List.mem_filter.mpr ⟨hl,hf⟩)
    refine List.any_eq_true.mpr ⟨l,hlc,?_⟩
    rw [litTrue_take a l _ (ATG.PaperII.Selector.literal_lt_width hc hlc)]
    exact ht

def firstTwo (x y:Bool)(i:Nat):Option Bool:=
  match i with | 0=>some x | 1=>some y | _=>none

theorem two_agree (f:CNF)(a:Word)(h:semanticVerify f a=true):
    ∀ c∈f,∀ l∈c,∀ b,firstTwo (a[0]?.getD false) (a[1]?.getD false) l.zeroBasedName=some b→
      a[l.zeroBasedName]?=some b:=by
  intro c hc l hl b hs
  have hlt:l.zeroBasedName<a.length:=by
    unfold semanticVerify at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have he: a.length=formulaWidth f:=h.1
    rw [he];exact ATG.PaperII.Selector.literal_lt_width hc hl
  cases hn:l.zeroBasedName with
  | zero=>
    have h0:0<a.length:=by simpa [hn] using hlt
    simpa [hn,firstTwo,List.getElem?_eq_getElem h0] using hs
  | succ n=>
    cases n with
    | zero=>
      have h1:1<a.length:=by simpa [hn] using hlt
      simpa [hn,firstTwo,List.getElem?_eq_getElem h1] using hs
    | succ n=>simp [hn,firstTwo] at hs

-- For every standard original satisfying assignment, one of the four
-- restricted formulas has an actual marked native satisfying assignment.
theorem restrict_two_raw (f:CNF)(a:Word)(h:semanticVerify f a=true):
    ∃x y b,RawParser.verify (encodeCNF (restrictCNF (firstTwo x y) f)) b=true:=by
  let x:=a[0]?.getD false
  let y:=a[1]?.getD false
  let r:=restrictCNF (firstTwo x y) f
  let b:=a.take (formulaWidth r)
  have hb:semanticVerify r b=true:=restrict_semantic _ _ _ h (two_agree f a h)
  exact ⟨x,y,b++[true],(RawParser.verify_iff _ _).mpr ⟨b,rfl,r,rfl,hb⟩⟩

abbrev Checker:=Word→Word→Bool
def Sound (Q:Checker):Prop:=∀F z,Q F z=true→∀a,RawParser.verify F a=false

-- Four signed PC branches. Actual proof payload specifies the selected
-- field checker and the full native single-field certificate for each branch.
abbrev Four:= (Bool→Bool→Bool×Word)
def branch (P Q:Checker)(f:CNF)(z:Four)(x y:Bool):Bool:=
  let r:=encodeCNF (restrictCNF (firstTwo x y) f)
  if (z x y).1 then Q r (z x y).2 else P r (z x y).2
def mixedAccept (P Q:Checker)(f:CNF)(z:Four):Bool:=
  branch P Q f z false false && branch P Q f z false true &&
  branch P Q f z true false && branch P Q f z true true

theorem mixed_branch (P Q:Checker)(f:CNF)(z:Four)
    (hz:mixedAccept P Q f z=true)(x y:Bool):branch P Q f z x y=true:=by
  unfold mixedAccept at hz
  simp only [Bool.and_eq_true] at hz
  cases x <;> cases y <;> tauto

theorem mixed_sound (P Q:Checker)(hP:Sound P)(hQ:Sound Q)
    (f:CNF)(z:Four)(hz:mixedAccept P Q f z=true)(a:Word):
    RawParser.verify (encodeCNF f) a=false:=by
  by_contra hn
  have htrue:RawParser.verify (encodeCNF f) a=true:=by
    cases h:RawParser.verify (encodeCNF f) a <;> simp_all
  obtain ⟨b,hb,g,hg,hgtrue⟩:=(RawParser.verify_iff _ _).mp htrue
  have he:g=f:=RawParser.formula_encoding_injective hg
  subst g
  obtain ⟨x,y,w,hw⟩:=restrict_two_raw f b hgtrue
  have hbranch:=mixed_branch P Q f z hz x y
  unfold branch at hbranch
  split at hbranch
  · rw [hQ _ _ hbranch w] at hw;contradiction
  · rw [hP _ _ hbranch w] at hw;contradiction

#print axioms restrict_lit_mem
#print axioms restrict_width
#print axioms restrict_semantic
#print axioms restrict_two_raw
#print axioms mixed_branch
#print axioms mixed_sound
end Z2819
