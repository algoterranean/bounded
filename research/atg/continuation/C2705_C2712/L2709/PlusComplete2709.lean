import PlusChecker2709
namespace ATG.PAResearch.L2709
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2669 ATG.PAResearch.L2677 ATG.PAResearch.L2701
set_option maxHeartbeats 3000000
theorem runPlus_append (prev:List DFormula) (a b:List Line):
    runLinesPlus prev (a++b) = (runLinesPlus prev a).bind (fun r=>runLinesPlus r b):=by
  induction a generalizing prev with
  | nil=>rfl
  | cons l ls ih=>
    simp only [List.cons_append,runLinesPlus]
    cases checkLinePlus prev l <;> simp [ih]

theorem runPlus_single {prev:List DFormula} {l:Line} {f:DFormula} (h:checkLinePlus prev l=some f):
    runLinesPlus prev [l]=some (f::prev):=by simp [runLinesPlus,h]

theorem runPlus_add_line {prev:List DFormula} {a:List Line} {out:List DFormula}
    {l:Line} {f:DFormula} (ha:runLinesPlus prev a=some out) (hl:checkLinePlus out l=some f):
    runLinesPlus prev (a++[l])=some (f::out):=by
  rw [runPlus_append,ha]; exact runPlus_single hl

theorem complete_plus_proof {f:DFormula} (p:PAProofPlus f):
    ∀ prev:List DFormula,∃ ls:List Line,∃ pre:List DFormula,
      runLinesPlus prev ls=some (f::pre++prev):=by
  induction p with
  | classicalC f g =>
    intro prev
    exact ⟨[(18,[gnumDF f,gnumDF g])],[],runPlus_single (classicalLine_exact prev f g)⟩
  | ident f =>
    intro prev
    exact ⟨[(0,[gnumDF f])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])⟩
  | k f g =>
    intro prev
    exact ⟨[(1,[gnumDF f,gnumDF g])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])⟩
  | s f g h =>
    intro prev
    exact ⟨[(2,[gnumDF f,gnumDF g,gnumDF h])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])⟩
  | dn f =>
    intro prev
    exact ⟨[(3,[gnumDF f])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])⟩
  | dn_intro f =>
    intro prev
    exact ⟨[(4,[gnumDF f])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])⟩
  | contra f g p ih =>
    intro prev
    obtain ⟨a,r,ha⟩:=ih prev
    refine ⟨a++[(5,[0])],.imp f g::r,?_⟩
    exact runPlus_add_line ha (by simp [checkLinePlus,checkLine])
  | @mp f g p q ihp ihq =>
    intro prev
    obtain ⟨a,r,ha⟩:=ihp prev
    obtain ⟨b,s,hb⟩:=ihq (.imp f g::r++prev)
    have hab:runLinesPlus prev (a++b)=some (f::s++(.imp f g::r++prev)):=by rw [runPlus_append,ha];exact hb
    have hidx:(f::s++(.imp f g::r++prev))[s.length+1]?=some (.imp f g):=by
      simp [List.getElem?_append_right]
    have hstep:checkLinePlus (f::s++(.imp f g::r++prev)) (6,[s.length+1,0])=some g:=by
      simp [checkLinePlus,checkLine,hidx]
    refine ⟨(a++b)++[(6,[s.length+1,0])],f::s++(.imp f g::r),?_⟩
    simpa [List.cons_append,List.append_assoc] using runPlus_add_line hab hstep
  | refl t =>
    intro prev
    exact ⟨[(7,[gnumTerm t])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeTerm_gnumTerm])⟩
  | eq_sub f s t =>
    intro prev
    exact ⟨[(8,[gnumDF f,gnumTerm s,gnumTerm t])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF,decodeTerm_gnumTerm])⟩
  | peano f h =>
    intro prev
    obtain ⟨i,hib,heq⟩:=List.mem_iff_getElem.mp h
    have hi:PeanoAxioms[i]?=some f:=List.getElem?_eq_some_iff.mpr ⟨hib,heq⟩
    exact ⟨[(9,[i])],[],runPlus_single (by simpa [checkLinePlus,checkLine] using hi)⟩
  | induction f =>
    intro prev
    exact ⟨[(10,[gnumDF f])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])⟩
  | @all_intro f p ih =>
    intro prev
    obtain ⟨a,r,ha⟩:=ih prev
    exact ⟨a++[(11,[0])],f::r,runPlus_add_line ha (by simp [checkLinePlus,checkLine])⟩
  | all_elim f t =>
    intro prev
    exact ⟨[(12,[gnumDF f,gnumTerm t])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF,decodeTerm_gnumTerm])⟩
  | all_distrib f g =>
    intro prev
    exact ⟨[(13,[gnumDF f,gnumDF g])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])⟩
  | all_shift f g =>
    intro prev
    exact ⟨[(14,[gnumDF f,gnumDF g])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])⟩
  | ex_intro f t =>
    intro prev
    exact ⟨[(15,[gnumDF f,gnumTerm t])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF,decodeTerm_gnumTerm])⟩
  | ex_dual f =>
    intro prev
    exact ⟨[(16,[gnumDF f])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])⟩
  | ex_dual_rev f =>
    intro prev
    exact ⟨[(17,[gnumDF f])],[],runPlus_single (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])⟩

theorem checkProofPlus_iff (f:DFormula):
    (∃ ls,checkProofPlus ls (gnumDF f)=true)↔Nonempty (PAProofPlus f):=by
  constructor
  · rintro ⟨ls,h⟩;exact checkProofPlus_sound h
  · rintro ⟨p⟩
    obtain ⟨ls,pre,hr⟩:=complete_plus_proof p []
    exact ⟨ls,by simp [checkProofPlus,hr]⟩


#print axioms runPlus_append
#print axioms complete_plus_proof
#print axioms checkProofPlus_iff
end ATG.PAResearch.L2709
