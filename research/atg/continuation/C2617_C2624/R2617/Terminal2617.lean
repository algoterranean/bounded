import Extension2617
namespace ATG.PAResearch.R2617
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585
open ATG.PAResearch.R2601 ATG.PAResearch.R2609 EFNative2545
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

-- Literal final field: last line index, exact EOF before trailing marker,
-- and actual hash-key lookup of negation of the already source-bound root.
def TerminalRecord (G:ArenaTables A)(K w b u count la lc root:A.α):Prop :=
  ∃i,NatField A P w b u i b∧ltP A i count∧
    KeyLookup A P G K (lineAt A P la lc i) (numA A 3) (A.succ root) A.zero A.zero

theorem terminalRecord_source (G:ArenaTables A)(K w b u count la lc root:A.α)
    (h:TerminalRecord A P G K w b u count la lc root):
    ∃i,ltP A i count∧PatMatch A P G K (fun _=>root) (.neg (.slot 0)) (lineAt A P la lc i):=by
  obtain ⟨i,_,hi,hk⟩:=h
  exact ⟨i,hi,PatMatch.neg hk.1 hk.2.1 hk.2.2.1 (PatMatch.slot 0)⟩

-- Free w,b,u,count,la,lc,root,K,G fields. Bind endLine i, then actual node j.
def terminalD : DFormula :=
  .ex (dand (natAt (.var 1) (.var 2) (.var 3) (.var 0) (.var 2))
    (dand (dlt (.var 0) (.var 4))
      (.ex (dand (dbeta (.var 6) (.var 7) (.var 1) (.var 0))
        (keyLookupD (.var 9) (.var 0) (numT 3) (.succ (.var 8)) .zero .zero (fun k=>.var (k+10)))))))

def terminalEnv (G:ArenaTables A)(K w b u count la lc root:A.α):A.Env
  | 0=>w | 1=>b | 2=>u | 3=>count | 4=>la | 5=>lc | 6=>root | 7=>K | j+8=>tableEnv A G j

theorem terminalD_eval (G:ArenaTables A)(K w b u count la lc root:A.α):
    feval E (terminalEnv A G K w b u count la lc root) terminalD↔
      TerminalRecord A P G K w b u count la lc root:=by
  let ρ:=terminalEnv A G K w b u count la lc root
  unfold terminalD TerminalRecord
  change (∃i,feval E (push i ρ) (dand _ _))↔_
  have he(i:A.α):feval E (push i ρ)
    (.ex (dand (dbeta (.var 6) (.var 7) (.var 1) (.var 0))
      (keyLookupD (.var 9) (.var 0) (numT 3) (.succ (.var 8)) .zero .zero (fun k=>.var (k+10)))))↔
    KeyLookup A P G K (lineAt A P la lc i) (numA A 3) (A.succ root) A.zero A.zero:=by
    change (∃j,feval E (push j (push i ρ)) (dand _ _))↔_
    have hg(j:A.α):TableTerms A P (push j (push i ρ)) G (fun k=>.var (k+10)):=by
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H]
    have hk(j:A.α):=keyLookupD_eval A P (push j (push i ρ)) G (fun k=>.var (k+10))
      (.var 9) (.var 0) (numT 3) (.succ (.var 8)) .zero .zero (hg j)
    constructor
    · rintro ⟨j,hj,hrow⟩
      have hr:=hk j
      rw [numT_eval A P] at hr
      have heq:j=lineAt A P la lc i:=hj
      exact heq ▸ hr.mp hrow
    · intro hrow
      have hr:=hk (lineAt A P la lc i)
      rw [numT_eval A P] at hr
      exact ⟨_,rfl,hr.mpr hrow⟩
  simp only [Arithmetic.dand_eval,natAt_eval A P,Arithmetic.dlt_eval E H,he]
  rfl

#print axioms terminalRecord_source
#print axioms terminalD_eval
end ATG.PAResearch.R2617
