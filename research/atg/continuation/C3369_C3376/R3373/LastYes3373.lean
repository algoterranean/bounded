import Std
namespace LastYes3373

theorem ordered_find {α:Type} (R:α→α→Prop) (asym:∀a b,R a b→¬R b a)
    (p:α→Bool)(xs:List α)(hs:List.Pairwise R xs)(z:α)
    (hz:xs.find? p=some z):
    p z=true ∧ ∀a,a∈xs→R a z→p a=false := by
  induction xs with
  | nil=>simp at hz
  | cons a xs ih=>
    obtain ⟨ha,ht⟩:=List.pairwise_cons.mp hs
    by_cases hp:p a=true
    · have hza:a=z:=by simpa [List.find?_cons,hp] using hz
      subst z
      refine ⟨hp,?_⟩
      intro b hb hba
      rcases List.mem_cons.mp hb with he|hm
      · subst b;exact False.elim ((asym a a hba) hba)
      · exact False.elim ((asym a b (ha b hm)) hba)
    · have ht':xs.find? p=some z:=by simpa [List.find?_cons,show p a=false from Bool.not_eq_true _ ▸ hp] using hz
      obtain ⟨hpos,hrest⟩:=ih ht ht'
      refine ⟨hpos,?_⟩
      intro b hb hba
      rcases List.mem_cons.mp hb with he|hm
      · subst b;exact Bool.not_eq_true _ ▸ hp
      · exact hrest b hm hba

theorem fin_order (n:Nat):List.Pairwise (fun (i j:Fin n)=>i<j) (List.finRange n) := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.finRange_succ,List.pairwise_cons]
    constructor
    · intro j hj
      obtain ⟨i,_,he⟩:=List.mem_map.mp hj
      rw [←he]; exact Fin.succ_pos i
    · apply List.pairwise_map.mpr
      exact ih.imp (fun h=>Fin.succ_lt_succ_iff.mpr h)

def firstDiff {n:Nat}(p w:Fin n→Bool):Option (Fin n):=
  (List.finRange n).find? (fun i=> p i != w i)
def lastYes {n:Nat}(p:Fin n→Bool):Option (Fin n):=
  (List.finRange n).reverse.find? (fun i=> !(p i))

theorem firstDiff_spec {n:Nat}(p w:Fin n→Bool)(i:Fin n)
    (h:firstDiff p w=some i):
    p i≠w i ∧ ∀j,j<i→p j=w j:=by
  obtain ⟨hp,he⟩:=ordered_find (fun (x y:Fin n)=>x<y)
    (fun a b h hb=>by omega) _ _ (fin_order n) i h
  refine ⟨by simpa using hp,?_⟩
  intro j hj
  have hq:=he j (List.mem_finRange j) hj
  simpa using hq

theorem firstDiff_exists {n:Nat}(p w:Fin n→Bool)(h:p≠w):
    ∃i,firstDiff p w=some i:=by
  cases he:firstDiff p w with
  | none=>
    exfalso;apply h;funext i
    have hh:=List.find?_eq_none.mp he i (List.mem_finRange i)
    simpa using hh
  | some i=>exact ⟨i,rfl⟩

theorem lastYes_spec {n:Nat}(p:Fin n→Bool)(i:Fin n)
    (h:lastYes p=some i):
    p i=false ∧ ∀j,i<j→p j=true:=by
  have hs:List.Pairwise (fun (x y:Fin n)=>y<x) (List.finRange n).reverse:=
    List.pairwise_reverse.mpr (fin_order n)
  obtain ⟨hp,he⟩:=ordered_find (fun (x y:Fin n)=>y<x)
    (fun a b h hb=>by omega) _ _ hs i h
  refine ⟨by simpa using hp,?_⟩
  intro j hj
  have hq:=he j (List.mem_reverse.mpr (List.mem_finRange j)) hj
  simpa using hq

theorem lastYes_none {n:Nat}(p:Fin n→Bool)(h:lastYes p=none):
    ∀i,p i=true:=by
  intro i
  have he:=List.find?_eq_none.mp h i (List.mem_reverse.mpr (List.mem_finRange i))
  simpa using he

-- A last positive receipt supplies a preimage agreeing THROUGH the
-- last zero. A negative receipt prohibits a valid zero-child witness.
-- No collection of all positive query witnesses is assumed.
def ZeroChild {n:Nat}(p w:Fin n→Bool)(i:Fin n):Prop:=
  (∀j,j<i→w j=p j)∧w i=false

theorem last_yes_contradiction {n:Nat}(p x:Fin n→Bool)
    (V:(Fin n→Bool)→Prop)(hx:V x)(hwrong:¬V p)
    (hyes:∀i,lastYes p=some i→∃w,V w∧ZeroChild p w i)
    (hno:∀i,p i=true→∀w,V w→¬ZeroChild p w i):False:=by
  cases h:lastYes p with
  | none=>
    have hne:p≠x:=by intro he;exact hwrong (he.symm ▸ hx)
    obtain ⟨i,hi⟩:=firstDiff_exists p x hne
    obtain ⟨hdiff,ha⟩:=firstDiff_spec p x i hi
    have hp:=lastYes_none p h i
    have hx0:x i=false:=by cases he:x i <;> simp_all
    exact hno i hp x hx ⟨fun j hj=>(ha j hj).symm,hx0⟩
  | some k=>
    obtain ⟨w,hw,hc⟩:=hyes k h
    have hne:p≠w:=by intro he;exact hwrong (he.symm ▸ hw)
    obtain ⟨i,hi⟩:=firstDiff_exists p w hne
    obtain ⟨hdiff,ha⟩:=firstDiff_spec p w i hi
    obtain ⟨hp0,hsuf⟩:=lastYes_spec p k h
    have hki:k<i:=by
      by_cases hlt:i<k
      · exact False.elim (hdiff (hc.1 i hlt).symm)
      · by_cases he:i=k
        · subst i;exact False.elim (hdiff (hp0.trans hc.2.symm))
        · omega
    have hp:=hsuf i hki
    have hw0:w i=false:=by cases he:w i <;> simp_all
    exact hno i hp w hw ⟨fun j hj=>(ha j hj).symm,hw0⟩

-- Arbitrary-model proof kernel. This uses only FP last/diff functions'
-- open identities and a single existential positive witness, no Fin
-- induction or external finite assumption on the represented length.
theorem model_last_yes {I W:Type}
    (before:I→I→Prop)(bit:W→I→Bool)(V:W→Prop)(p x:W)
    (last:Option I)(diff:W→Option I)
    (hx:V x)(hwrong:¬V p)
    (hdiff:∀w,p≠w→∃i,diff w=some i∧bit p i≠bit w i∧
      ∀j,before j i→bit p j=bit w j)
    (hlastNone:last=none→∀i,bit p i=true)
    (hlastSome:∀k,last=some k→bit p k=false∧∀i,before k i→bit p i=true)
    (horder:∀i k,before i k∨i=k∨before k i)
    (hyes:∀k,last=some k→∃w,V w∧(∀j,before j k→bit w j=bit p j)∧bit w k=false)
    (hno:∀i,bit p i=true→∀w,V w→
      ¬((∀j,before j i→bit w j=bit p j)∧bit w i=false)):False:=by
  cases he:last with
  | none=>
    have hne:p≠x:=by intro he;exact hwrong (he.symm ▸ hx)
    obtain ⟨i,_,hn,ha⟩:=hdiff x hne
    have hp:=hlastNone he i
    have hw:bit x i=false:=by cases h:bit x i <;>simp_all
    exact hno i hp x hx ⟨fun j hj=>(ha j hj).symm,hw⟩
  | some k=>
    obtain ⟨w,hw,hpref,hbit⟩:=hyes k he
    have hne:p≠w:=by intro he;exact hwrong (he.symm ▸ hw)
    obtain ⟨i,_,hn,ha⟩:=hdiff w hne
    obtain ⟨hpk,hs⟩:=hlastSome k he
    rcases horder i k with hlt|heq|hgt
    · exact hn (hpref i hlt).symm
    · subst i;exact hn (hpk.trans hbit.symm)
    · have hp:=hs i hgt
      have h0:bit w i=false:=by cases h:bit w i <;>simp_all
      exact hno i hp w hw ⟨fun j hj=>(ha j hj).symm,h0⟩

#print axioms ordered_find
#print axioms fin_order
#print axioms firstDiff_spec
#print axioms firstDiff_exists
#print axioms lastYes_spec
#print axioms lastYes_none
#print axioms last_yes_contradiction
#print axioms model_last_yes
end LastYes3373
