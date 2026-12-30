import OneBitWire2819
namespace Z2827
open ATG.PaperII Z2819
abbrev FieldChecker := Word → Checker

def fixVar (i:Nat)(s:Bool)(j:Nat):Option Bool:= if j=i then some s else none
def restrictAt (f:CNF)(i:Nat)(s:Bool):CNF:=restrictCNF (fixVar i s) f

theorem restrict_at_raw (f:CNF)(a:Word)(i:Nat)(h:semanticVerify f a=true):
    ∃s b, RawParser.verify (encodeCNF (restrictAt f i s)) b=true:=by
  let s:=a[i]?.getD false
  let r:=restrictAt f i s
  let b:=a.take (formulaWidth r)
  have agree:∀c∈f,∀ l∈c,∀ v,fixVar i s l.zeroBasedName=some v→a[l.zeroBasedName]?=some v:=by
    intro c hc l hl v hv
    have ha:l.zeroBasedName<a.length:=by
      simp only [semanticVerify,Bool.and_eq_true,beq_iff_eq] at h
      rw [h.1]
      exact ATG.PaperII.Selector.literal_lt_width hc hl
    unfold fixVar at hv
    split at hv
    · rename_i he
      have hi:i<a.length:=he ▸ ha
      simpa [he,s,List.getElem?_eq_getElem hi] using hv
    · contradiction
  have hb:semanticVerify r b=true:=restrict_semantic _ _ _ h agree
  exact ⟨s,b++[true],(RawParser.verify_iff _ _).mpr ⟨b,rfl,r,rfl,hb⟩⟩

-- Explicit binary tree, raw proof syntax. Leaf carries binary modulus word,
-- split carries unary variable index, two recursively encoded children.
inductive Tree where
| leaf (p z:Word)
| split (i:Nat)(left right:Tree)

def Tree.depth : Tree→Nat
| .leaf _ _=>0
| .split _ l r=>1+max l.depth r.depth

def encodeTree : Tree→Word
| .leaf p z=>true::ConePack.encode [p,z]
| .split i l r=>false::ConePack.encode [List.replicate i true,encodeTree l,encodeTree r]

-- Fixed depth fuel; exactly two children and exactly two leaf fields.
def checkTree (prime:Word→Bool)(C:FieldChecker)(bound:Nat) :
    Nat→CNF→Word→Bool
| k,f,true::w =>
  match ConePack.decode w with
  | some [p,z] => prime p && C p (encodeCNF f) z
  | _=>false
| k+1,f,false::w =>
  match ConePack.decode w with
  | some [ix,l,r] =>
      ix.all id && decide (ix.length<bound) &&
      checkTree prime C bound k (restrictAt f ix.length false) l &&
      checkTree prime C bound k (restrictAt f ix.length true) r
  | _=>false
| _,_,_=>false

def semanticTree (prime:Word→Bool)(C:FieldChecker)(bound:Nat): CNF→Tree→Bool
| f,.leaf p z=>prime p && C p (encodeCNF f) z
| f,.split i l r=>decide (i<bound) &&
    semanticTree prime C bound (restrictAt f i false) l &&
    semanticTree prime C bound (restrictAt f i true) r

theorem tree_encoding_exact (prime:Word→Bool)(C:FieldChecker)(bound k:Nat)(f:CNF)(t:Tree)
    (h:t.depth≤k):
    checkTree prime C bound k f (encodeTree t)=semanticTree prime C bound f t:=by
  induction t generalizing f k with
  | leaf p z=>cases k <;> simp [encodeTree,checkTree,ConePack.decode_complete,semanticTree]
  | split i l r ihl ihr=>
    cases k with
    | zero=>simp [Tree.depth] at h
    | succ k=>
      have hl:l.depth≤k:=by simp [Tree.depth] at h;omega
      have hr:r.depth≤k:=by simp [Tree.depth] at h;omega
      simp [encodeTree,checkTree,ConePack.decode_complete,semanticTree,ihl _ _ hl,ihr _ _ hr]

theorem checked_tree_sound (prime:Word→Bool)(C:FieldChecker)(hs:∀p,prime p=true→Sound (C p))
    (bound k:Nat)(f:CNF)(w:Word)
    (h:checkTree prime C bound k f w=true):
      ∀a,RawParser.verify (encodeCNF f) a=false:=by
  induction k generalizing f w with
  | zero=>
    cases w with
    | nil=>simp [checkTree] at h
    | cons b w=>cases b with
      | false=>simp [checkTree] at h
      | true=>
        simp only [checkTree] at h
        split at h
        · rename_i p z he
          simp only [Bool.and_eq_true] at h
          exact hs p h.1 _ _ h.2
        · contradiction
  | succ k ih=>
    cases w with
    | nil=>simp [checkTree] at h
    | cons b w=>cases b with
      | true=>
        simp only [checkTree] at h
        split at h
        · rename_i p z he
          simp only [Bool.and_eq_true] at h
          exact hs p h.1 _ _ h.2
        · contradiction
      | false=>
        simp only [checkTree] at h
        split at h
        · rename_i ix l r he
          simp only [Bool.and_eq_true] at h
          intro a
          by_contra hn
          have ht:RawParser.verify (encodeCNF f) a=true:=by cases hc:RawParser.verify (encodeCNF f) a <;> simp_all
          obtain ⟨b,hb,g,hg,hgtrue⟩:=(RawParser.verify_iff _ _).mp ht
          have he:g=f:=RawParser.formula_encoding_injective hg
          subst g
          obtain ⟨s,z,hz⟩:=restrict_at_raw f b ix.length hgtrue
          cases s with
          | false=>rw [ih _ _ h.1.2 z] at hz;contradiction
          | true=>rw [ih _ _ h.2 z] at hz;contradiction
        · contradiction

def checker (prime:Word→Bool)(C:FieldChecker)(k:Nat)(F w:Word):Bool:=
  match RawParser.parse F with
  | some f=>checkTree prime C (formulaWidth f) k f w
  | none=>false

theorem checker_accept (prime:Word→Bool)(C:FieldChecker)(k:Nat)(f:CNF)(t:Tree)(h:t.depth≤k):
    checker prime C k (encodeCNF f) (encodeTree t)=semanticTree prime C (formulaWidth f) f t:=by
  simp [checker,RawParser.parse_complete,tree_encoding_exact _ _ _ _ _ _ h]
theorem checker_sound (prime:Word→Bool)(C:FieldChecker)(hs:∀p,prime p=true→Sound (C p))(k:Nat):
    Sound (checker prime C k):=by
  intro F w h a
  unfold checker at h
  split at h
  · rename_i f he
    rw [←RawParser.parse_sound he]
    exact checked_tree_sound prime C hs _ _ _ _ h a
  · contradiction
theorem checker_complete (prime:Word→Bool)(C:FieldChecker)(p:Word)(hp:prime p=true)
    (hc:Complete (C p))(k:Nat):Complete (checker prime C k):=by
  intro F hf hu
  obtain ⟨f,hf⟩:=hf
  obtain ⟨z,hz⟩:=hc F ⟨f,hf⟩ hu
  rw [←RawParser.parse_sound hf] at hz ⊢
  refine ⟨encodeTree (.leaf p z),?_⟩
  rw [checker_accept _ _ _ _ _ (Nat.zero_le k)]
  simp [semanticTree,hp,hz]

#print axioms restrict_at_raw
#print axioms tree_encoding_exact
#print axioms checked_tree_sound
#print axioms checker_accept
#print axioms checker_sound
#print axioms checker_complete
end Z2827
