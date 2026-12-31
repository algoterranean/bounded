import VariableGraph3478
import LiteralTerm3462

namespace G3478
open G3470 G3462
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.PrefixVerifier
open PaperI.TerminalFormula
set_option maxHeartbeats 3000000

def BoundedTerminal (M:Model)(C:M.Num)(v:Bool)(E F:M.Str):Prop :=
  ∃T q b n:M.Num,∃W:M.Str,
    M.le T C∧M.le q C∧M.le b C∧M.le n C∧M.le (M.length W) C∧
    Eval M (terminalNums M q b n T) (terminalStrings M E F W) (firstRecord v)

theorem forget_bound (M:Model)(C:M.Num)(v:Bool)(E F:M.Str) :
    BoundedTerminal M C v E F→TerminalI M v E F := by
  rintro ⟨T,q,b,n,W,_,_,_,_,_,h⟩
  exact ⟨T,q,b,n,W,h⟩

def actualVal (M:Model)(F A:M.Str):Prop :=
  Eval M (fun _=>M.zero) (rawInputs M F A) ordinaryRawVerifierFormula

-- A physical bounded receipt accompanied by the actual challenge
-- check (or its real positive SAT witness), not an unbounded sign oracle.
def QCap (M:Model)(C:M.Num)(E F w:M.Str):Prop :=
  (BoundedTerminal M C true E F∧∃a:M.Str,M.le (M.length a) C∧actualVal M F a)∨
    (BoundedTerminal M C false E F∧¬actualVal M F w)

universe u

theorem local_signU{α : Type u} (P : α→Prop) (B : α→Prop) (yes no : Prop)
    (hb:∀ w,P w→B w) (hcase:∀w,B w→(yes ∧ ∃a,P a)∨(no∧¬P w))
    (hdummy:∃w,B w) (hexcl:yes→no→False) :
    (yes ↔ ∃a,P a) ∧ (no ↔ ¬∃a,P a) := by
  obtain ⟨u,hu⟩:=hdummy
  constructor
  · constructor
    · intro hy
      rcases hcase u hu with ⟨_,h⟩|⟨hn,_⟩
      · exact h
      · exact False.elim (hexcl hy hn)
    · rintro ⟨a,ha⟩
      rcases hcase a (hb a ha) with ⟨hy,_⟩|⟨_,hn⟩
      · exact hy
      · exact False.elim (hn ha)
  · constructor
    · intro hn h
      obtain ⟨a,ha⟩:=h
      rcases hcase a (hb a ha) with ⟨hy,_⟩|⟨_,hbad⟩
      · exact hexcl hy hn
      · exact hbad ha
    · intro h
      rcases hcase u hu with ⟨_,hy⟩|⟨hn,_⟩
      · exact False.elim (h hy)
      · exact hn

theorem actual_cap_sign {P:Structure}{M:Model}(B:Bridge P M)(S:SharpContext B)
    (O:TraceOrder M)(H:FullFormula.Satisfies M V0.Axiom)(C:M.Num)(E F:M.Str)
    (hcap:∀w:M.Str,M.le (M.length w) (suc M (M.length F))→QCap M C E F w) :
    (BoundedTerminal M C true E F↔OrdinarySatI M F) ∧
    (BoundedTerminal M C false E F↔¬OrdinarySatI M F) := by
  change (BoundedTerminal M C true E F↔∃a:M.Str,actualVal M F a) ∧ (BoundedTerminal M C false E F↔¬∃a:M.Str,actualVal M F a)
  apply local_signU (α:=M.Str) (actualVal M F) (fun w:M.Str=>M.le (M.length w) (suc M (M.length F))) (BoundedTerminal M C true E F) (BoundedTerminal M C false E F)
  · intro w hw
    exact val_width M H F w _ hw
  · intro w hw
    rcases hcap w hw with ⟨hy,a,ha,hv⟩|⟨hn,hbad⟩
    · exact Or.inl ⟨hy,a,hv⟩
    · exact Or.inr ⟨hn,hbad⟩
  · obtain ⟨u,hu,_⟩:=(V0.comp_semantics M .falsum .zero (fun _=>M.zero) (fun _=>F)).mp
      (H _ (V0.Axiom.compOf .zero .falsum) (fun _=>M.zero) (fun _=>F))
    let s:SEnv M:=fun _=>F
    let A:=basic_facts M H s
    exact ⟨u,le_trans A H s _ _ _ hu (A.B9 _)⟩
  · intro hy hn
    have h:=actual_TerminalI_sign B S O E F true false (forget_bound M C true E F hy) (forget_bound M C false E F hn)
    contradiction

#print axioms local_signU
#print axioms forget_bound
#print axioms actual_cap_sign
end G3478
