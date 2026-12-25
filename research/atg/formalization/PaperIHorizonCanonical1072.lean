import PaperIHorizonCut1072
import MonotoneTV0

/-! The arbitrary-base cut is an actual model of the literal Cook--Nguyen
old language V0 and TV0. Canonical strings retain every canonical ambient
string whose length is retained; this is not a selected-hull model. -/
namespace ATG.PaperIHorizonCanonical1072
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.PaperIHorizonCut1072 ATG.TwoSorted ATG.StandardV0
open ATG.BoundedCanonicalTransfer Filter
noncomputable section
set_option maxHeartbeats 1500000

abbrev CWord (b:Base):= {w:S // CanonS w ∧ At b (Len w)}

def canonical (b:Base):Model where
  Num:=Num b
  Str:=CWord b
  zero:=(model b).zero
  one:=(model b).one
  add:=(model b).add
  mul:=(model b).mul
  length:=fun w=>⟨Len w.val,w.property.2⟩
  le:=(model b).le
  bit:=fun a w=>Bit a.val w.val

def embed (b:Base):InitialEmbedding (canonical b) ambient where
  num:=Subtype.val
  str:=Subtype.val
  num_injective:=fun {_ _} h=>Subtype.ext h
  str_injective:=fun {_ _} h=>Subtype.ext h
  map_zero:=rfl
  map_one:=rfl
  map_add:=add_literal b
  map_mul:=mul_literal b
  map_length:=fun _=>rfl
  map_le:=fun _ _=>Iff.rfl
  map_bit:=fun _ _=>Iff.rfl
  num_initial:=fun a y h=>⟨⟨y,at_initial a.property h⟩,rfl⟩

theorem canonical_reps_at (b:Base)(s:SEnv (canonical b)):
    ∃ r:SR,Srep r=(embed b).sImage s ∧ ∀ j i,Canon (r j i) := by
  have hs : ∀ (a:S),∃ g:Nat→List Bool,ofStrings g=a:=fun a=>Quotient.exists_rep a
  let r : SR:=fun j=>Classical.choose (hs (s j).val)
  have hr : ∀ j,ofStrings (r j)=(s j).val:=fun j=>Classical.choose_spec (hs (s j).val)
  refine ⟨fun j i=>trim (r j i),?_,fun j i=>trim_canon _⟩
  funext j
  change trimS (ofStrings (r j))=(s j).val
  rw [hr j]
  exact (s j).property.1

theorem nrep_at (b:Base)(n:NEnv (canonical b)):Nrep (fun j=>nr (n j))=(embed b).nImage n :=
  funext fun j=>nr_exact (n j)

theorem eval_coordinates (b:Base)(p:Formula)(n:NEnv (canonical b))(s:SEnv (canonical b))
    (sr:SR)(hs:Srep sr=(embed b).sImage s):
    Eval (canonical b) n s p ↔ ∀ᶠ i in (U:Filter Nat),
      Eval stdModel (natAt (fun j=>nr (n j)) i) (strAt sr i) p := by
  rw [(embed b).bounded_absoluteness,←nrep_at b n,←hs,bounded_los]

theorem universal_transfer (b:Base)(p:Formula)(h:UniversalTruth stdCanonical p):
    UniversalTruth (canonical b) p := by
  intro n s
  obtain ⟨sr,hs,hcanon⟩:=canonical_reps_at b s
  apply (eval_coordinates b p n s sr hs).mpr
  apply Filter.Eventually.of_forall
  intro i
  let s' : SEnv stdCanonical:=fun j=>⟨sr j i,hcanon j i⟩
  have he:stdInclusion.sImage s'=strAt sr i:=rfl
  exact (std_absoluteness p (natAt (fun j=>nr (n j)) i) s').mp (h _ _)

theorem comprehension (a:Base)(p:Formula)(n:NEnv (canonical a))(s:SEnv (canonical a))(b:Num a):
    ∃ t:CWord a,(canonical a).le ((canonical a).length t) b ∧ ∀ x:Num a,
      (canonical a).bit x t ↔ ((canonical a).le x b ∧ x≠b) ∧
      Eval (canonical a) (push x n) s p := by
  obtain ⟨t,ht,hb⟩:=ambient_comprehension p ((embed a).nImage n) ((embed a).sImage s) b.val
  have hle:leM (Len (trimS t)) b.val:=ht ▸ trimS_length t
  have hp:At a (Len (trimS t)):=at_initial b.property hle
  refine ⟨⟨trimS t,trimS_canon t,hp⟩,hle,?_⟩
  intro x
  change Bit x.val (trimS t) ↔ (leM x.val b.val ∧ x≠b) ∧ _
  rw [trimS_bit,hb x.val]
  have he:=((embed a).bounded_absoluteness p (push x n) s).symm
  rw [(embed a).push_image] at he
  change (Eval ambient (push x.val ((embed a).nImage n)) ((embed a).sImage s) p ↔ _) at he
  unfold ltM
  exact and_congr (and_congr Iff.rfl (not_congr ⟨Subtype.ext,congrArg Subtype.val⟩)) he

theorem canonical_V0 (a:Base):FullFormula.Satisfies (canonical a) V0.Axiom := by
  apply V0.satisfies_base
  · intro p hp
    exact universal_transfer a p (std_basic p hp)
  · intro p n s b
    obtain ⟨t,ht,he⟩:=comprehension a p n s b
    exact ⟨t,ht,fun x hx=>(he x).trans ⟨fun h=>h.2,fun h=>⟨hx,h⟩⟩⟩

/-- All literal polynomially bounded standard canonical witnesses are present,
with genuine bounded-matrix truth, in every arbitrary-base canonical cut. -/
theorem bounded_witness (a:Base)(p:Formula)(b:NTerm)(h:StandardWitness p b)
    (n:NEnv (canonical a))(s:SEnv (canonical a)):
    ∃ t:CWord a,(canonical a).le ((canonical a).length t) (evalTerm (canonical a) n s b) ∧
      Eval (canonical a) n (push t s) p := by
  let nr' : NR:=fun j=>nr (n j)
  have hn:Nrep nr'=(embed a).nImage n:=nrep_at _ _
  obtain ⟨sr,hs,hcanon⟩:=canonical_reps_at a s
  have hw:∀ i,∃ t:List Bool,Canon t ∧
      t.length≤evalTerm stdModel (natAt nr' i) (strAt sr i) b ∧
      Eval stdModel (natAt nr' i) (push t (strAt sr i)) p:=
    fun i=>h (natAt nr' i) (strAt sr i) (fun j=>hcanon j i)
  let w:Nat→List Bool:=fun i=>Classical.choose (hw i)
  have hw':∀ i,Canon (w i) ∧
      (w i).length≤evalTerm stdModel (natAt nr' i) (strAt sr i) b ∧
      Eval stdModel (natAt nr' i) (push (w i) (strAt sr i)) p:=fun i=>Classical.choose_spec (hw i)
  have hbound:leM (Len (ofStrings w)) (evalTerm ambient (Nrep nr') (Srep sr) b):=by
    rw [eval_term_seq]
    exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun i=>(hw' i).2.1)
  rw [hn,hs,←(embed a).term_preservation b n s] at hbound
  have hp:At a (Len (ofStrings w)):=at_initial (evalTerm (canonical a) n s b).property hbound
  let t:CWord a:=⟨ofStrings w,(canonS_rep _).mpr (Filter.Eventually.of_forall fun i=>(hw' i).1),hp⟩
  refine ⟨t,hbound,?_⟩
  apply ((embed a).bounded_absoluteness p n (push t s)).mpr
  have he:=(bounded_los p nr' (push w sr)).mpr
    (Filter.Eventually.of_forall fun i=>by rw [stringAt_push];exact (hw' i).2.2)
  rw [stringRep_push,hn,hs] at he
  have hpush:(embed a).sImage (push t s)=push (ofStrings w) ((embed a).sImage s):=by
    funext j;cases j <;> rfl
  rw [hpush]
  exact he

theorem canonical_TV0 (a:Base):FullFormula.Satisfies (canonical a) ATG.MonotoneTV0.TV0Axiom := by
  intro p hp n s
  rcases hp with h|rfl
  · exact canonical_V0 a p h n s
  · obtain ⟨t,_,ht⟩:=bounded_witness a _ _ ATG.MonotoneTV0.standard_total n s
    exact ⟨t,ht⟩

#print axioms embed
#print axioms eval_coordinates
#print axioms universal_transfer
#print axioms comprehension
#print axioms canonical_V0
#print axioms bounded_witness
#print axioms canonical_TV0
end
end ATG.PaperIHorizonCanonical1072
