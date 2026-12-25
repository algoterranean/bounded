import PaperISparseClosure1074
import PaperIIIGenericScanHost

/-! Genuine fixed literal reference code in every model of V0. The
existential reference-name binder in H_s/T_s is not an escape through
nonstandard choices: every finite marked literal has exactly one instance
in any model of the original language, with the exact bits and length.
Universal guarded use of the same literal name is semantically equivalent
in every such model, not just in the two constructed witnesses. -/
namespace PaperI.SparseLiteralReference1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
open PaperI.SparseSyntax1074 PaperI.SparseClosure1074
open ATGPaperIIIV0Arith ATGPaperIIIModEntail
open ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanHost
open ATG.PaperII.Loader
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem literalBits_model (M:Model)(w:Bits)(j:Nat)(ν:NEnv M)(σ:SEnv M):
    Eval M ν σ (literalBits w j)↔
      ∀ k<w.length,(M.bit (nv M (j+k)) (σ 0) ↔ bitAt w k):=by
  induction w generalizing j with
  | nil=>simp [literalBits,Eval]
  | cons b w ih=>
    rw [literalBits,Eval,ih]
    have hb:Eval M ν σ (if b then .bit (natTerm j) 0 else .not (.bit (natTerm j) 0))↔
        (M.bit (nv M j) (σ 0)↔b=true):=by
      cases b with
      | false=>
        change (¬M.bit (evalTerm M ν σ (natTerm j)) (σ 0)) ↔ (M.bit (nv M j) (σ 0)↔false=true)
        rw [evalNatTerm_generic]
        simp [nv]
      | true=>
        change M.bit (evalTerm M ν σ (natTerm j)) (σ 0) ↔ (M.bit (nv M j) (σ 0)↔true=true)
        rw [evalNatTerm_generic]
        simp [nv]
    rw [hb]
    constructor
    · rintro ⟨h0,h1⟩ k hk
      cases k with
      | zero=>simpa [bitAt] using h0
      | succ k=>
        have h:=h1 k (by simp at hk;omega)
        simpa [bitAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    · intro h
      refine ⟨by simpa [bitAt] using h 0 (by simp),?_⟩
      intro k hk
      simpa [bitAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (k+1) (by simp;omega)

theorem literal_model (M:Model)(w:Bits)(E:M.Str):
    Lit M E w↔M.length E=nv M w.length ∧ ∀ k<w.length,(M.bit (nv M k) E↔bitAt w k):=by
  unfold Lit literalWord
  simp only [Eval,evalTerm,evalNatTerm_generic]
  rw [literalBits_model]
  simp [nv]

theorem literal_exists (M:Model)(HV:Satisfies M V0.Axiom)(w:Bits)
    (hmark:∃ k,w.length=k+1 ∧ bitAt w k)(σ:SEnv M):
    ∃ E:M.Str,Lit M E w:=by
  obtain ⟨E,hBits,hMatrix⟩:=fixedWord_create M HV w σ hmark
  have hL:=hMatrix (fun _=>M.zero) (fun _=>E) 0 rfl
  have hlen:M.length E=nv M w.length:=by
    change Eval M (fun _=>M.zero) (fun _=>E) (fixedWordMatrix w 0) at hL
    exact (show M.length E=evalTerm M (fun _=>M.zero) (fun _=>E) (natTerm w.length) from hL.1).trans
      (evalNatTerm_generic _ _ _ _)
  refine ⟨E,(literal_model _ _ _).mpr ⟨hlen,?_⟩⟩
  intro k hk
  exact hBits k

theorem literal_unique (M:Model)(HV:Satisfies M V0.Axiom)(w:Bits)(E G:M.Str)
    (hE:Lit M E w)(hG:Lit M G w):E=G:=by
  have h1:=(literal_model M w E).mp hE
  have h2:=(literal_model M w G).mp hG
  let σ:SEnv M:=fun j=>if j=0 then E else G
  let BF:=basic_facts M HV σ
  have hSE:Eval M (fun _=>M.zero) σ V0.SE:=HV (.bounded V0.SE)
    (V0.Axiom.basicOf (by simp [V0.basic])) _ _
  change ((M.length E=M.length G)∧∀ j:M.Num,M.le j (M.length E)→
    (M.le j (M.length E) ∧ j≠M.length E)→
    ((M.bit j E→M.bit j G)∧(M.bit j G→M.bit j E)))→E=G at hSE
  apply hSE
  refine ⟨h1.1.trans h2.1.symm,?_⟩
  intro j _ hj
  rw [h1.1] at hj
  obtain ⟨k,hk,rfl⟩:=numeral_strict_exhaust BF j w.length hj
  have he: M.bit (nv M k) E↔M.bit (nv M k) G:=(h1.2 k hk).trans (h2.2 k hk).symm
  exact ⟨he.mp,he.mpr⟩

theorem marked_reference_literal_unique (M:Model)(HV:Satisfies M V0.Axiom)(R:Code)(σ:SEnv M):
    ∃ ref:M.Str,Lit M ref (markedCode .search R) ∧
      ∀ ref':M.Str,Lit M ref' (markedCode .search R) → ref'=ref:=by
  let raw:=List.replicate R.q true ++ false::bodyBits .search R.q R.rows
  have hm:∃ k,(markedCode .search R).length=k+1∧bitAt (markedCode .search R) k:=by
    change ∃k,(mark raw).length=k+1∧bitAt (mark raw) k
    exact ⟨raw.length,by simp [mark],by simp [mark,bitAt]⟩
  obtain ⟨ref,href⟩:=literal_exists M HV _ hm σ
  exact ⟨ref,href,fun ref' hr'=>literal_unique M HV _ ref' ref hr' href⟩

def Hguarded (s a:Nat)(R:Bits):FullFormula:=
  .allS (.implies (.bounded (literalWord R)) (Hbody s a))
def Tguarded (s a:Nat)(R:Bits):FullFormula:=
  .allS (.implies (.bounded (literalWord R)) (Tbody s a))

theorem fixed_guarded_H (M:Model)(HV:Satisfies M V0.Axiom)(s a:Nat)(R:Code)
    (ν:NEnv M)(σ:SEnv M):
    Holds M ν σ (H s a (markedCode .search R))↔Holds M ν σ (Hguarded s a (markedCode .search R)):=by
  obtain ⟨r,hr,hu⟩:=marked_reference_literal_unique M HV R σ
  change (∃ ref:M.Str,Eval M ν (push ref σ) (literalWord (markedCode .search R))∧
    Holds M ν (push ref σ) (Hbody s a))↔
    (∀ ref:M.Str,Eval M ν (push ref σ) (literalWord (markedCode .search R))→Holds M ν (push ref σ) (Hbody s a))
  have hLit (ref:M.Str):Eval M ν (push ref σ) (literalWord (markedCode .search R))↔Lit M ref (markedCode .search R):=
    lit_env M _ ν (fun _=>M.zero) (push ref σ) (fun _=>ref) rfl
  constructor
  · rintro ⟨ref,hL,h⟩ ref' hL'
    have he:ref=ref':=(hu ref ((hLit ref).mp hL)).trans (hu ref' ((hLit ref').mp hL')).symm
    exact he ▸ h
  · intro h
    exact ⟨r,(hLit r).mpr hr,h r ((hLit r).mpr hr)⟩

theorem fixed_guarded_T (M:Model)(HV:Satisfies M V0.Axiom)(s a:Nat)(R:Code)
    (ν:NEnv M)(σ:SEnv M):
    Holds M ν σ (T s a (markedCode .search R))↔Holds M ν σ (Tguarded s a (markedCode .search R)):=by
  obtain ⟨r,hr,hu⟩:=marked_reference_literal_unique M HV R σ
  change (∃ ref:M.Str,Eval M ν (push ref σ) (literalWord (markedCode .search R))∧
    Holds M ν (push ref σ) (Tbody s a))↔
    (∀ ref:M.Str,Eval M ν (push ref σ) (literalWord (markedCode .search R))→Holds M ν (push ref σ) (Tbody s a))
  have hLit (ref:M.Str):Eval M ν (push ref σ) (literalWord (markedCode .search R))↔Lit M ref (markedCode .search R):=
    lit_env M _ ν (fun _=>M.zero) (push ref σ) (fun _=>ref) rfl
  constructor
  · rintro ⟨ref,hL,h⟩ ref' hL'
    have he:ref=ref':=(hu ref ((hLit ref).mp hL)).trans (hu ref' ((hLit ref').mp hL')).symm
    exact he ▸ h
  · intro h
    exact ⟨r,(hLit r).mpr hr,h r ((hLit r).mpr hr)⟩

#print axioms literalBits_model
#print axioms literal_model
#print axioms literal_exists
#print axioms literal_unique
#print axioms marked_reference_literal_unique
#print axioms fixed_guarded_H
#print axioms fixed_guarded_T
end
end PaperI.SparseLiteralReference1075
