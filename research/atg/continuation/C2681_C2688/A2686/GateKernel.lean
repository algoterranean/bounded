import PaperI
import PaperII
namespace ATG.PaperII.PaidGate2686
open ATG.PaperII PaperI.Native

def flip (l : Literal) : Literal := ⟨l.zeroBasedName,!l.positive⟩

def andGate (z a b : Literal) : CNF := [[flip z,a],[flip z,b],[z,flip a,flip b]]

theorem flip_eval (w : Word) (l : Literal) (h : l.zeroBasedName<w.length) :
    litTrue w (flip l)=!litTrue w l := by
  rcases l with ⟨i,p⟩
  change i<w.length at h
  simp only [litTrue,flip,List.getElem?_eq_getElem h]
  cases p <;> cases w[i] <;> decide

theorem and_gate_exact (w : Word) (z a b : Literal)
    (hz : z.zeroBasedName<w.length) (ha : a.zeroBasedName<w.length) (hb : b.zeroBasedName<w.length) :
    Selector.bodyTrue (andGate z a b) w ↔ litTrue w z=(litTrue w a && litTrue w b) := by
  have h1 := flip_eval w z hz
  have h2 := flip_eval w a ha
  have h3 := flip_eval w b hb
  simp [Selector.bodyTrue,andGate,h1,h2,h3]
  cases hx:litTrue w a <;> cases hy:litTrue w b <;> cases hs:litTrue w z <;> simp [hx,hy,hs]

/-- For actual native rowIndex and legal code, a single enabled row in
any Boolean-bit projection agrees with the exact table lookup. -/
def selectRowBit (k : Kind) (C : Code) (F : Bits) (cfg : Config) (f : Row→Bool) : Bool :=
  (List.range C.rows.length).any fun i =>
    (i == rowIndex k cfg.state (inputSymbol F cfg.inputHead) (scannedWork k cfg)) &&
    f (C.rows.getD i (defaultRow C.q))

theorem selected_row_exact (k : Kind) (C : Code) (F : Bits) (cfg : Config) (f : Row→Bool)
    (h : rowIndex k cfg.state (inputSymbol F cfg.inputHead) (scannedWork k cfg)<C.rows.length) :
    selectRowBit k C F cfg f=f (actualRule k C F cfg) := by
  have hh : selectRowBit k C F cfg f=true ↔ f (actualRule k C F cfg)=true := by
    unfold selectRowBit actualRule
    simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨i,hi,he,hv⟩;subst i;exact hv
    · intro hv;exact ⟨_,h,rfl,hv⟩
  cases hl : selectRowBit k C F cfg f <;> cases hr : f (actualRule k C F cfg) <;> simp_all

#print axioms flip_eval
#print axioms and_gate_exact
#print axioms selected_row_exact
end ATG.PaperII.PaidGate2686
