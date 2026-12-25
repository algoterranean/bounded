import GrammarVPVCodedSubstitution

/-! Classical LK directly over formed CFormula source syntax, not just
the expanded operation language. Source universal axioms carry the
explicit literal realization match to the checked CN schema instance
and a formed-term substitution. -/
namespace ATG.GrammarVPVCodedSourceLK
open ATG.GrammarVPVSorted ATG.GrammarVPVLanguage ATG.GrammarVPVFormation
open ATG.GrammarVPVAllFormedNamed ATG.GrammarVPVCodedSubstitution
open ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVProofSemantics ATG.GrammarVPVLK
noncomputable section

abbrev CContext {k : Nat} (ctx : Fin k→Ty) := List (CFormula ctx)
def cBot {k : Nat} {ctx : Fin k→Ty} : CFormula ctx := .mat .falsum

inductive CDerive : {k : Nat}→{ctx : Fin k→Ty}→CContext ctx→CContext ctx→Prop where
  | id {k : Nat} {ctx : Fin k→Ty} (a : CFormula ctx) :
      CDerive [a] [a]
  | theoryAxiom {k : Nat} {ctx : Fin k→Ty} (a : Universal) (ha : a∈CodedVPV)
      (sub : CSubs a.ctx ctx) (p : CMatrix k ctx)
      (hp : realizeMatrix p=msubst (fun j=>realizeTerm (sub j)) a.matrix) :
      CDerive [] [.mat p]
  | botL {k : Nat} {ctx : Fin k→Ty} : CDerive (ctx:=ctx) [cBot] []
  | struct {k : Nat} {ctx : Fin k→Ty} {Γ Δ Γ' Δ' : CContext ctx}
      (d : CDerive Γ Δ) (hl : ∀ q∈Γ,q∈Γ') (hr : ∀ q∈Δ,q∈Δ') : CDerive Γ' Δ'
  | cut {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx} {p : CFormula ctx}
      (l : CDerive Γ (p::Δ)) (r : CDerive (p::Γ) Δ) : CDerive Γ Δ
  | impL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx} {a b : CFormula ctx}
      (l : CDerive Γ (a::Δ)) (r : CDerive (b::Γ) Δ) : CDerive (.impl a b::Γ) Δ
  | impR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx} {a b : CFormula ctx}
      (d : CDerive (a::Γ) (b::Δ)) : CDerive Γ (.impl a b::Δ)
  | allL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx} {s : Ty} {p : CFormula (PushCtx s ctx)}
      (t : CTerm k ctx s) (d : CDerive (cinstantiate p t::Γ) Δ) :
      CDerive (.all s p::Γ) Δ
  | allR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx} {s : Ty} {p : CFormula (PushCtx s ctx)}
      (d : CDerive (Γ.map (cweaken s)) (p::Δ.map (cweaken s))) :
      CDerive Γ (.all s p::Δ)
  | eqRefl {k : Nat} {ctx : Fin k→Ty} {s : Ty} (t : CTerm k ctx s) :
      CDerive [] [.mat (.equal t t)]
  | eqReplace {k : Nat} {ctx : Fin k→Ty} {s : Ty} (a b : CTerm k ctx s) (p : CFormula (PushCtx s ctx)) :
      CDerive [.mat (.equal a b),cinstantiate p a] [cinstantiate p b]
  | matrixImpForward {k : Nat} {ctx : Fin k→Ty} (a b : CMatrix k ctx) :
      CDerive [.mat (.impl a b)] [.impl (.mat a) (.mat b)]
  | matrixImpBackward {k : Nat} {ctx : Fin k→Ty} (a b : CMatrix k ctx) :
      CDerive [.impl (.mat a) (.mat b)] [.mat (.impl a b)]

theorem map_cweaken {k : Nat} {ctx : Fin k→Ty} (s : Ty) (Γ : CContext ctx) :
    (Γ.map (cweaken s)).map realizeFormula=(Γ.map realizeFormula).map (weaken s) := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro a _
  exact realize_cweaken s a

theorem source_translation {k : Nat} {ctx : Fin k→Ty} {Γ Δ : CContext ctx}
    (d : CDerive Γ Δ) :
    Derive CodedVPV (Γ.map realizeFormula) (Δ.map realizeFormula) := by
  induction d with
  | id a=>exact Derive.id _
  | theoryAxiom a ha sub p hp=>
    change Derive CodedVPV [] [.mat (realizeMatrix p)]
    rw [hp]
    exact Derive.theoryAxiom a ha _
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

def CProvable (p : CFormula EmptyCtx) : Prop := CDerive [] [p]

theorem formed_syntactic_source_independent :
    ¬CProvable formedSourceNterm ∧ ¬CProvable (cNot formedSourceNterm) := by
  constructor
  · intro d
    exact formedSource_independent.1 (source_translation d)
  · intro d
    exact formedSource_independent.2 (source_translation d)

#print axioms map_cweaken
#print axioms source_translation
#print axioms formed_syntactic_source_independent
end
end ATG.GrammarVPVCodedSourceLK
