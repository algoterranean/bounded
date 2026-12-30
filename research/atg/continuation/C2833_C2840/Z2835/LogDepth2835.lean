import TreeCost2827
namespace Z2835
open ATG.PaperII Z2819 Z2827

def uniqueNames : List Nat→List Nat
| []=>[]
| a::xs=>if a∈xs then uniqueNames xs else a::uniqueNames xs

theorem unique_mem (xs:List Nat)(i:Nat):i∈uniqueNames xs↔i∈xs:=by
  induction xs with
  | nil=>simp [uniqueNames]
  | cons a xs ih=>
    simp only [uniqueNames]
    split
    · rename_i h
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · intro hi
        rcases hi with e|hi
        · simpa [e] using h
        · exact hi
    · simp [ih]

theorem unique_nodup (xs:List Nat):(uniqueNames xs).Nodup:=by
  induction xs with
  | nil=>simp [uniqueNames]
  | cons a xs ih=>
    simp only [uniqueNames]
    split
    · exact ih
    · rename_i h
      simp [unique_mem,ih,h]

theorem unique_length (xs:List Nat):(uniqueNames xs).length≤xs.length:=by
  induction xs with
  | nil=>simp [uniqueNames]
  | cons a xs ih=>
    simp only [uniqueNames]
    split <;> simp_all <;> omega

def names (f:CNF):List Nat := uniqueNames (f.flatMap (fun c=>c.map Literal.zeroBasedName))
def varCount (f:CNF):Nat := (names f).length
def logCap (f:CNF):Nat := Nat.log2 (max 1 (varCount f))
def minusCap (f:CNF):Nat := logCap f-1

theorem names_iff (f:CNF)(i:Nat):i∈names f ↔ ∃c∈f,∃l∈c,l.zeroBasedName=i:=by
  simp [names,unique_mem,List.mem_flatMap,List.mem_map]
theorem names_nodup (f:CNF):(names f).Nodup:=unique_nodup _
theorem names_bound (f:CNF)(i:Nat)(h:i∈names f):i<formulaWidth f:=by
  obtain ⟨c,hc,l,hl,rfl⟩:=(names_iff f i).mp h
  exact ATG.PaperII.Selector.literal_lt_width hc hl
theorem varCount_le_occurrences (f:CNF):
    varCount f≤(f.map List.length).sum:=by
  unfold varCount names
  have h:=unique_length (f.flatMap (fun c=>c.map Literal.zeroBasedName))
  simpa [List.length_flatMap,List.map_map,Function.comp_def] using h

-- Retain original support, not support of the progressively restricted CNF.
def supportTree (I:List Nat):Nat→Word→Bool
| _,true::w => match ConePack.decode w with | some [_,_]=>true | _=>false
| k+1,false::w=>match ConePack.decode w with
    | some [ix,l,r]=>ix.all id && I.contains ix.length &&
      supportTree I k l && supportTree I k r
    | _=>false
| _,_=>false

def allowed (I:List Nat):Tree→Bool
| .leaf _ _=>true
| .split i l r=>I.contains i && allowed I l && allowed I r

theorem support_exact (I:List Nat)(k:Nat)(t:Tree)(h:t.depth≤k):
    supportTree I k (encodeTree t)=allowed I t:=by
  induction t generalizing k with
  | leaf p z=>cases k <;> simp [supportTree,encodeTree,allowed,ConePack.decode_complete]
  | split i l r ihl ihr=>
    cases k with
    | zero=>simp [Tree.depth] at h
    | succ k=>
      have hl:l.depth≤k:=by simp [Tree.depth] at h;omega
      have hr:r.depth≤k:=by simp [Tree.depth] at h;omega
      simp [supportTree,encodeTree,allowed,ConePack.decode_complete,ihl _ hl,ihr _ hr]

def capChecker (prime:Word→Bool)(C:FieldChecker)(cap:CNF→Nat)(F w:Word):Bool:=
  match RawParser.parse F with
  | some f => checkTree prime C (formulaWidth f) (cap f) f w &&
                supportTree (names f) (cap f) w
  | none=>false

def Mlog (prime:Word→Bool)(C:FieldChecker):Checker:=capChecker prime C logCap
def MlogMinus (prime:Word→Bool)(C:FieldChecker):Checker:=capChecker prime C minusCap

theorem capChecker_sound (prime:Word→Bool)(C:FieldChecker)(cap:CNF→Nat)
    (hs:∀p,prime p=true→Sound (C p)):Sound (capChecker prime C cap):=by
  intro F w h a
  unfold capChecker at h
  split at h
  · rename_i f he
    simp only [Bool.and_eq_true] at h
    rw [←RawParser.parse_sound he]
    exact checked_tree_sound prime C hs _ _ _ _ h.1 a
  · contradiction

theorem capChecker_accept (prime:Word→Bool)(C:FieldChecker)(cap:CNF→Nat)
    (f:CNF)(t:Tree)(h:t.depth≤cap f):
    capChecker prime C cap (encodeCNF f) (encodeTree t)=
      (semanticTree prime C (formulaWidth f) f t && allowed (names f) t):=by
  simp [capChecker,RawParser.parse_complete,tree_encoding_exact _ _ _ _ _ _ h,support_exact _ _ _ h]

theorem capChecker_decode (prime:Word→Bool)(C:FieldChecker)(cap:CNF→Nat)
    (f:CNF)(w:Word)(h:capChecker prime C cap (encodeCNF f) w=true):
    ∃t:Tree,encodeTree t=w∧t.depth≤cap f∧
      semanticTree prime C (formulaWidth f) f t=true∧allowed (names f) t=true:=by
  simp only [capChecker,RawParser.parse_complete,Bool.and_eq_true] at h
  obtain ⟨t,hw,hd,hsem⟩:=tree_leaves prime C (formulaWidth f) (cap f) f w h.1
  refine ⟨t,hw,hd,hsem,?_⟩
  rw [←hw,support_exact _ _ _ hd] at h
  exact h.2

theorem capChecker_complete (prime:Word→Bool)(C:FieldChecker)(cap:CNF→Nat)
    (p:Word)(hp:prime p=true)(hc:Complete (C p)):Complete (capChecker prime C cap):=by
  intro F hf hu
  obtain ⟨f,hf⟩:=hf
  obtain ⟨z,hz⟩:=hc F ⟨f,hf⟩ hu
  rw [←RawParser.parse_sound hf] at hz ⊢
  refine ⟨encodeTree (.leaf p z),?_⟩
  rw [capChecker_accept _ _ _ _ _ (Nat.zero_le _)]
  simp [semanticTree,allowed,hp,hz]

theorem capChecker_mono (prime:Word→Bool)(C:FieldChecker)(cap₁ cap₂:CNF→Nat)
    (hle:∀f,cap₁ f≤cap₂ f)(F w:Word)(h:capChecker prime C cap₁ F w=true):
    capChecker prime C cap₂ F w=true:=by
  cases hp:RawParser.parse F with
  | none=>simp [capChecker,hp] at h
  | some f=>
    rw [←RawParser.parse_sound hp] at h ⊢
    obtain ⟨t,rfl,hd,hsem,hallow⟩:=capChecker_decode prime C cap₁ f w h
    rw [capChecker_accept _ _ _ _ _ (Nat.le_trans hd (hle f)),hsem,hallow]
    rfl

theorem log_minus_mono (prime:Word→Bool)(C:FieldChecker)(F w:Word)
    (h:MlogMinus prime C F w=true):Mlog prime C F w=true:=
  capChecker_mono prime C minusCap logCap (fun _=>Nat.sub_le _ _) F w h

#print axioms names_iff
#print axioms names_nodup
#print axioms names_bound
#print axioms varCount_le_occurrences
#print axioms support_exact
#print axioms capChecker_sound
#print axioms capChecker_accept
#print axioms capChecker_decode
#print axioms capChecker_complete
#print axioms capChecker_mono
#print axioms log_minus_mono
end Z2835
