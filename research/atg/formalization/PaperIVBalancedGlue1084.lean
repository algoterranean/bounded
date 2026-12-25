import PaperIVBalancedBlockExact1084

/-! Actual incidence-table extension connecting the two cost copies to
the current inputs and to N's actual output map. The source output
selectors form an ordinary one-hot table, not a function oracle.
Two blocks of XOR links are emitted by bounded comprehension. -/
namespace ATG.PaperIVBalanced1084
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083

def glueCount (m e:E) : E := add m (mul (numeral 2) (dim e))
def glueCountM (M:Model) (m e:M.Num) := M.add m (M.mul (nv M 2) (suc M e))
def glueRow (m i g e:E) : E := add m (blockPos (dim e) g i)
def glueRowM (M:Model) (m i g e:M.Num) := M.add m (blockPosM M (suc M e) g i)

def glueRecipe (r i g a:E) (j:Nat) (z:E) : P :=
  if j=0 then
    or (and (eq g zero) (eq a (blockWire r zero i)))
      (and (eq g one) (existsN r fun v=>and (bit (index r i v) 4) (eq a (blockWire r zero v))))
  else if j=1 then eq a (blockWire r (succ g) i)
  else eq a z

def GlueRecipe (M:Model) (r i g a z:M.Num) (j:Nat) (s:SEnv M) : Prop :=
  if j=0 then (g=M.zero ∧ a=blockWireM M r M.zero i) ∨
    (g=M.one ∧ ∃ v,M.le v r ∧ tableM M r i v (s 4) ∧ a=blockWireM M r M.zero v)
  else if j=1 then a=blockWireM M r (suc M g) i else a=z

def glueBit (u rp r m e z:E) (j:Nat) : P :=
  or (and (lt u (mul m (dim rp))) (bit u j))
    (existsN one fun g=>existsN e fun i=>existsN rp fun a=>
      and (eq u (index rp (glueRow m i g e) a)) (glueRecipe r i g a j z))

def GlueBit (M:Model) (rp r m e z u:M.Num) (j:Nat) (s:SEnv M) : Prop :=
  (strict M u (M.mul m (suc M rp)) ∧ M.bit u (s j)) ∨
    ∃ g,M.le g M.one ∧ ∃ i,M.le i e ∧ ∃ a,M.le a rp ∧
      u=indexM M rp (glueRowM M m i g e) a ∧ GlueRecipe M r i g a z j s

def GlueEmit (M:Model) (rp r m e z:M.Num) (s q:SEnv M) : Prop :=
  (∀ j,j<3→∀ u,strict M u (M.mul (glueCountM M m e) (suc M rp))→
    (M.bit u (q j) ↔ GlueBit M rp r m e z u j s)) ∧
  (∀ k,strict M k (glueCountM M m e)→ (M.bit k (q 3) ↔ strict M k m ∧ M.bit k (s 3)))

theorem glue_bit_semantics (M:Model) (n:NEnv M) (s:SEnv M) (j:Nat) :
    Eval M n s ((glueBit (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) j) 0) ↔
      GlueBit M (n 1) (n 2) (n 3) (n 4) (n 5) (n 0) j s := by
  by_cases hj:j=0 <;> by_cases hj1:j=1 <;>
    simp [hj,hj1,glueBit,GlueBit,glueRecipe,GlueRecipe,glueRow,glueRowM,glueCount,glueCountM,
      blockPos,blockPosM,blockWire,blockWireM,tableM,index,indexM,dim,strict,existsN,free,bit,eq,le,lt,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,add,mul,zero,one,succ,numeral,Eval,evalTerm,push,
      evalNatTerm_generic,suc,nv]

theorem glue_tables_exist (M:Model) (HV:Satisfies M V0.Axiom) (rp r m e z:M.Num) (s:SEnv M) :
    ∃ q,GlueEmit M rp r m e z s q := by
  let n:NEnv M:=fun j=>if j=0 then rp else if j=1 then r else if j=2 then m else if j=3 then e else z
  let b:=M.mul (glueCountM M m e) (suc M rp)
  have make (j:Nat) : ∃ X:M.Str,∀ u,strict M u b→(M.bit u X ↔ GlueBit M rp r m e z u j s) := by
    obtain ⟨X,_,h⟩:=comprehension_of_satisfies M HV
      ((glueBit (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) j) 0) n s b
    exact ⟨X,fun u hu=>(h u hu).trans (glue_bit_semantics M (push u n) s j)⟩
  obtain ⟨A,hA⟩:=make 0
  obtain ⟨B,hB⟩:=make 1
  obtain ⟨C,hC⟩:=make 2
  obtain ⟨D,_,hD⟩:=comprehension_of_satisfies M HV ((and (lt (free 0) (free 1)) (bit (free 0) 3)) 0)
    (fun _=>m) s (glueCountM M m e)
  refine ⟨fun j=>if j=0 then A else if j=1 then B else if j=2 then C else D,?_,?_⟩
  · intro j hj u hu
    have h:j=0 ∨ j=1 ∨ j=2 := by omega
    rcases h with rfl|rfl|rfl
    · exact hA u hu
    · exact hB u hu
    · exact hC u hu
  · intro k hk
    simpa [lt,free,bit,PaperI.NativeFormula.and,Eval,evalTerm,push,strict] using hD k hk

theorem glue_row_bound (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m e i g:M.Num)
    (hi:M.le i e) (hg:M.le g M.one) :
    strict M (glueRowM M m i g e) (glueCountM M m e) := by
  let F:=basic_facts M HV s
  have hg' : strict M g (nv M 2) := by
    have h1 : nv M 1=M.one := zero_add F HV s _
    rw [←h1] at hg
    exact (F.B11 _ _).mp hg
  have hb:=rect_inside_general F HV s g g i (suc M e) (le_refl F _) ((F.B11 _ _).mp hi)
  have hh:=strict_le_trans F HV s _ _ _ hb (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hg'))
  exact add_strict_left F HV s _ _ m hh

theorem glue_row_ge (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m e i g:M.Num) :
    M.le m (glueRowM M m i g e) := (basic_facts M HV s).B8 _ _

theorem glue_rows_coverage (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m e k:M.Num)
    (hk:strict M k (glueCountM M m e)) :
    strict M k m ∨ ∃ g,M.le g M.one ∧ ∃ i,M.le i e ∧ k=glueRowM M m i g e := by
  let F:=basic_facts M HV s
  by_cases ho:strict M k m
  · exact Or.inl ho
  · have hem : M.le m k := by
      rcases F.B10 k m with h|h
      · have he:k=m:=by by_contra hn;exact ho ⟨h,hn⟩
        rw [he];exact le_refl F _
      · exact h
    obtain ⟨d,hd⟩:=(le_difference F HV s _ _).mp hem
    have hb : strict M d (M.mul (nv M 2) (suc M e)) := by
      constructor
      · rcases F.B10 d (M.mul (nv M 2) (suc M e)) with h|h
        · exact h
        · have he:=F.B7 _ _ hk.1 (by rw [←hd]; exact add_le_add_left F HV s _ _ m h)
          exact False.elim (hk.2 he)
      · intro he; exact hk.2 (by rw [←hd,he]; rfl)
    obtain ⟨g,hg,i,hi,hdi⟩:=rectangle_coverage M HV s (nv M 2) (suc M e) d
      (fun h=>F.B1 e h) hb
    have hg' : M.le g M.one := by
      have h1:nv M 1=M.one := zero_add F HV s _
      rw [←h1];exact (F.B11 _ _).mpr hg
    exact Or.inr ⟨g,hg',i,(F.B11 _ _).mpr hi,by rw [←hd,hdi];rfl⟩

end ATG.PaperIVBalanced1084
