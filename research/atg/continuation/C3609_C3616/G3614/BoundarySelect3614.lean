import FormedHeader3558
import BinaryPVGrammarIndependence

namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare ATG.BinaryPVSelect
open ATG.BinaryPVCut
open ATG.BinaryPVSharpSearch1071 ATG.BinaryPVBoundedInduction
open ATG.PaperII.BinarySourceSharpSlim2418
noncomputable section
set_option maxHeartbeats 4000000

-- The searched index is a numerical i <= |x|, never an unbounded
-- choice.  The literal probe has context [i,x,parameters].
def halvingProbeSub3614 {n:Nat}:Sub (n+1) (n+2):=
  Fin.cases (ms (.var 1) (.var 0)) (fun j=>.var j.succ.succ)

def halvingProbe3614 {n:Nat}(p:OpenFormula (n+1)):Sharp (n+2):=
  .openF (openSub halvingProbeSub3614 p)

def firstTrue3614 {n:Nat}(p:OpenFormula (n+1)):Term (n+1):=
  selTerm (halvingProbe3614 p) (.var 0)

def boundary3614 {n:Nat}(p:OpenFormula (n+1)):Term (n+1):=
  ms (.var 0) (predT (firstTrue3614 p))

theorem probe_standard3614 {n:Nat}(p:OpenFormula (n+1))(x:Args n)(y i:Nat):
    Holds standardStructure (extend i (extend y x)) (bEmbed (sharpB (halvingProbe3614 p)))↔
      standardEval (extend (msp y i) x) p:=by
  change Holds standardStructure (extend i (extend y x)) (embedOpen (openSub halvingProbeSub3614 p))↔_
  rw [openSub_exact]
  have he:envSub standardStructure (extend i (extend y x)) halvingProbeSub3614=
      extend (msp y i) x:=by
    funext j;cases j using Fin.cases <;> rfl
  rw [he]; exact standard_open _ _

theorem boundary_standard3614 {n:Nat}(p:OpenFormula (n+1))(x:Args n)(y:Nat)
    (h0:standardEval (extend 0 x) p)(hy:¬standardEval (extend y x) p):
    let b:=evalTerm (boundary3614 p) (extend y x)
    ¬standardEval (extend b x) p∧standardEval (extend (msp b 1) x) p:=by
  classical
  have hend:standardEval (extend (msp y y.size) x) p:=by
    rw [msp_after_size y y.size (le_refl _)]; exact h0
  let Q:Nat→Prop:=fun i=>standardEval (extend (msp y i) x) p
  have hex:∃i,Q i:=⟨y.size,hend⟩
  let i:=Nat.find hex
  have hi:Q i:=Nat.find_spec hex
  have hil:i≤y.size:=Nat.find_min' hex hend
  have him:∀ j < i,¬Q j:=fun j hj=>Nat.find_min hex hj
  have hip : 0 < i := by
    by_contra hn
    have hz:i=0:=by omega
    have hh:=hi
    change standardEval (extend (msp y i) x) p at hh
    rw [hz,show msp y 0=y by simp [msp]] at hh
    exact hy hh
  have hs:evalTerm (firstTrue3614 p) (extend y x)=i:=by
    apply selTerm_first
    · exact hil
    · exact (probe_standard3614 p x y i).mpr hi
    · intro j hj h;exact him j hj ((probe_standard3614 p x y j).mp h)
  have hb:evalTerm (boundary3614 p) (extend y x)=msp y (i-1):=by
    change msp y (evalCode predCode (fun _=>evalTerm (firstTrue3614 p) (extend y x)))=_
    rw [pred_exact,hs]
  dsimp only
  rw [hb]
  refine ⟨him (i-1) (by omega),?_⟩
  have he:msp (msp y (i-1)) 1 = msp y i:=by
    rw [show msp (msp y (i-1)) 1=msp y (i-1)/2 by simp [msp],←msp_next]
    congr 1;omega
  rw [he]
  exact hi

#print axioms probe_standard3614
#print axioms boundary_standard3614
end
end G3510
