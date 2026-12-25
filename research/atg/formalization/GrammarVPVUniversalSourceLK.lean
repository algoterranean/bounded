import GrammarVPVCodedSourceLK

/-! Literal source axioms and direct source substitutions; all standard-true
universal source theories inherit the same actual two countermodels. -/
namespace ATG.GrammarVPVUniversalSourceLK
open ATG.GrammarVPVSorted ATG.GrammarVPVLanguage ATG.GrammarVPVFormation
open ATG.GrammarVPVAllFormedNamed ATG.GrammarVPVCodedSubstitution
open ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVProofSemantics ATG.GrammarVPVLK ATG.GrammarVPVCodedSourceLK
noncomputable section

structure LiteralAxiom where
  k : Nat
  ctx : Fin k→Ty
  matrix : CMatrix k ctx

def realizeAxiom (a : LiteralAxiom) : Universal := ⟨a.k,a.ctx,realizeMatrix a.matrix⟩
def Image (T : Set LiteralAxiom) : Set Universal :=
  {a | ∃ b∈T,realizeAxiom b=a}
def SourceTrue (T : Set LiteralAxiom) : Prop :=
  ∀ a∈T,∀ x,satisfies x (realizeMatrix a.matrix)

theorem image_std (T : Set LiteralAxiom) (h : SourceTrue T) : Models Std (Image T) := by
  rintro a ⟨b,hb,rfl⟩ x
  exact (satM_std _ _).mpr (h b hb x)

theorem image_cut (T : Set LiteralAxiom) (h : SourceTrue T) : Models Cut (Image T) := by
  rintro a ⟨b,hb,rfl⟩ x
  exact (satM_cut _ _).mpr (universal_transfer (realizeMatrix b.matrix) (h b hb) x)

inductive UDerive (T : Set LiteralAxiom) : {k : Nat}→{ctx : Fin k→Ty}→CContext ctx→CContext ctx→Prop where
  | id {k : Nat} {ctx : Fin k→Ty} (a : CFormula ctx) :
      UDerive T [a] [a]
  | theoryAxiom {k : Nat} {ctx : Fin k→Ty} (a : LiteralAxiom) (ha : a∈T)
      (sub : CSubs a.ctx ctx) :
      UDerive T [] [.mat (cmsubst sub a.matrix)]
  | botL {k : Nat} {ctx : Fin k→Ty} : UDerive T (ctx:=ctx) [cBot] []
  | struct {k : Nat} {ctx : Fin k→Ty} {Γ Δ Γ' Δ' : CContext ctx}
      (d : UDerive T Γ Δ) (hl : ∀ q∈Γ,q∈Γ') (hr : ∀ q∈Δ,q∈Δ') : UDerive T Γ' Δ'
  | cut {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx} {p : CFormula ctx}
      (l : UDerive T Γ (p::Δ)) (r : UDerive T (p::Γ) Δ) : UDerive T Γ Δ
  | impL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx} {a b : CFormula ctx}
      (l : UDerive T Γ (a::Δ)) (r : UDerive T (b::Γ) Δ) : UDerive T (.impl a b::Γ) Δ
  | impR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx} {a b : CFormula ctx}
      (d : UDerive T (a::Γ) (b::Δ)) : UDerive T Γ (.impl a b::Δ)
  | allL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx} {s : Ty} {p : CFormula (PushCtx s ctx)}
      (t : CTerm k ctx s) (d : UDerive T (cinstantiate p t::Γ) Δ) :
      UDerive T (.all s p::Γ) Δ
  | allR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx} {s : Ty} {p : CFormula (PushCtx s ctx)}
      (d : UDerive T (Γ.map (cweaken s)) (p::Δ.map (cweaken s))) :
      UDerive T Γ (.all s p::Δ)
  | eqRefl {k : Nat} {ctx : Fin k→Ty} {s : Ty} (t : CTerm k ctx s) :
      UDerive T [] [.mat (.equal t t)]
  | eqReplace {k : Nat} {ctx : Fin k→Ty} {s : Ty} (a b : CTerm k ctx s) (p : CFormula (PushCtx s ctx)) :
      UDerive T [.mat (.equal a b),cinstantiate p a] [cinstantiate p b]
  | matrixImpForward {k : Nat} {ctx : Fin k→Ty} (a b : CMatrix k ctx) :
      UDerive T [.mat (.impl a b)] [.impl (.mat a) (.mat b)]
  | matrixImpBackward {k : Nat} {ctx : Fin k→Ty} (a b : CMatrix k ctx) :
      UDerive T [.impl (.mat a) (.mat b)] [.mat (.impl a b)]

theorem source_translation {T : Set LiteralAxiom} {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx}
    (d : UDerive T Γ Δ) :
    Derive (Image T) (Γ.map realizeFormula) (Δ.map realizeFormula) := by
  induction d with
  | id a=>exact Derive.id _
  | theoryAxiom a ha sub=>
    change Derive (Image T) [] [.mat (realizeMatrix (cmsubst sub a.matrix))]
    rw [realize_cmsubst]
    exact Derive.theoryAxiom (T:=Image T) (realizeAxiom a) (show realizeAxiom a ∈ Image T from ⟨a,ha,rfl⟩) _
  | botL=>exact Derive.botL
  | struct d hl hr ih=>
    apply Derive.struct ih
    · intro p hp
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
      exact List.mem_map.mpr ⟨a,hl a ha,rfl⟩
    · intro p hp
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
      exact List.mem_map.mpr ⟨a,hr a ha,rfl⟩
  | cut l r il ir=>exact Derive.cut il ir
  | impL l r il ir=>exact Derive.impL il ir
  | impR d ih=>exact Derive.impR ih
  | allL t d ih=>
    simp only [List.map_cons,realize_cinstantiate] at ih
    exact Derive.allL (realizeTerm t) ih
  | allR d ih=>
    simp only [List.map_cons,map_cweaken] at ih
    exact Derive.allR ih
  | eqRefl t=>exact Derive.eqRefl (realizeTerm t)
  | eqReplace a b p=>
    simp only [List.map_cons,List.map_nil,realizeFormula,realizeMatrix,realize_cinstantiate]
    exact Derive.eqReplace (realizeTerm a) (realizeTerm b) (realizeFormula p)
  | matrixImpForward a b=>exact Derive.matrixImpForward (realizeMatrix a) (realizeMatrix b)
  | matrixImpBackward a b=>exact Derive.matrixImpBackward (realizeMatrix a) (realizeMatrix b)

def UProvable (T : Set LiteralAxiom) (p : CFormula EmptyCtx) : Prop := UDerive T [] [p]

/-- Every standard-true set of literal intrinsic source universal
axioms, with direct source substitutions and no realization-matching
assumption, has both countermodels to a proof of N_term or its negation. -/
theorem universal_source_independent (T : Set LiteralAxiom) (h : SourceTrue T) :
    ¬UProvable T formedSourceNterm ∧ ¬UProvable T (cNot formedSourceNterm) := by
  constructor
  · intro d
    have hproof := theorem_sound Cut (image_cut T h) (source_translation d)
    exact formedSource_cut_false ((sat_cut _ _).mp hproof)
  · intro d
    have hproof := theorem_sound Std (image_std T h) (source_translation d)
    exact ((sat_std _ _).mp hproof) formedSource_std

#print axioms image_std
#print axioms image_cut
#print axioms source_translation
#print axioms universal_source_independent
end
end ATG.GrammarVPVUniversalSourceLK
