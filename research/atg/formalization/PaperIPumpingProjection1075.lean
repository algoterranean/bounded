import PaperIPumpingProjectionRows1075

/-! The literal projectionMatrix is satisfied by the genuine G_J physical
rows and the exact terminal and binary rule tables. -/
namespace ATG.PaperIPumpingProjection1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarRuleProjection
open ATG.GrammarWholeFormula ATG.GrammarBounded
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingRuleRows1074 ATG.PaperIPumpingFields1074 ATG.PaperIPumpingModelParse1073
open ATG.PaperIPumpingRaw1074 ATG.PaperIPumpingRawExact1074 ATG.PaperIPumpingRecord1074
open ATG.PaperIPumpingProjectionRows1075 ATG.PaperIPumpingTables1073 ATG.GuardedResourcePrograms
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent

def numEnv (M : Model) (q w m : M.Num) : NEnv M :=
  fun i=>if i=0 then q else if i=1 then w else m
def strEnv (M : Model) (D G T B : M.Str) : SEnv M :=
  fun i=>if i=0 then D else if i=1 then G else if i=2 then T else B

variable {M : Model} (A : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include A HV ss

theorem terminal_physical (D G : M.Str) (J q w z a : M.Num)
    (hJ : M.le M.one J) (ha : M.le a q) (hpow : Rel M cnExp ss w z)
    (HD : FieldSem M ss D J q w z) (HG : RawSem M D G J q w) :
    termRule M a M.zero ↔
      ∃ r,strict M r (rows M J) ∧ ¬M.bit (startM M q w r) G ∧
        M.bit (idxM M (offsetM M q w r M.zero) w a) D := by
  constructor
  · intro h
    obtain ⟨r,hr,hR⟩ := term_cover A HV ss J a hJ h
    obtain ⟨ht,_,hA,_,_⟩ := proj_row A HV ss D G J q w z r a M.zero M.zero hJ hpow HD HG hr hR
    exact ⟨r,hr,fun h=>(one_positive A HV ss).2 (ht.mp h),(hA a ha).mpr rfl⟩
  · rintro ⟨r,hr,ht,hA⟩
    obtain ⟨a',b,g,hR⟩ := data_total A HV ss J r hJ hr
    obtain ⟨ht',_,hA',_,_⟩ := proj_row A HV ss D G J q w z r a' b g hJ hpow HD HG hr hR
    have he := (hA' a ha).mp hA
    subst a'
    have hBound := data_bounds A HV ss J r a b g hJ hR
    have hg : g=M.zero := hBound.2.2.resolve_right (fun he=>ht (ht'.mpr he))
    exact (data_terminal A HV ss J r a b g hR hg).1

theorem binary_physical (D G : M.Str) (J q w z a b c : M.Num)
    (hJ : M.le M.one J) (ha : M.le a q) (hb : M.le b q) (hc : M.le c q)
    (hpow : Rel M cnExp ss w z) (HD : FieldSem M ss D J q w z) (HG : RawSem M D G J q w) :
    binRule M J a b c ↔
      ∃ r,strict M r (rows M J) ∧ M.bit (startM M q w r) G ∧
        M.bit (idxM M (offsetM M q w r M.zero) w a) D ∧
        M.bit (idxM M (offsetM M q w r M.one) w b) D ∧
        M.bit (idxM M (offsetM M q w r (twoM M)) w c) D := by
  constructor
  · intro H
    obtain ⟨r,hr,hR,he⟩ := bin_cover A HV ss J a b c hJ H
    obtain ⟨ht,_,hA,hB,hC⟩ := proj_row A HV ss D G J q w z r a b M.one hJ hpow HD HG hr hR
    exact ⟨r,hr,ht.mpr rfl,(hA a ha).mpr rfl,(hB b hb).mpr rfl,(hC c hc).mpr he.symm⟩
  · rintro ⟨r,hr,ht,hA,hB,hC⟩
    obtain ⟨a',b',g,hR⟩ := data_total A HV ss J r hJ hr
    obtain ⟨ht',_,hA',hB',hC'⟩ := proj_row A HV ss D G J q w z r a' b' g hJ hpow HD HG hr hR
    have ha' := (hA' a ha).mp hA
    have hb' := (hB' b hb).mp hB
    have hc' := (hC' c hc).mp hC
    subst a'; subst b'
    subst c
    exact data_binary A HV ss J r a b g hR (ht'.mp ht)

theorem terminal_construct (D G T B : M.Str) (J q w z : M.Num)
    (hJ : M.le M.one J) (hpow : Rel M cnExp ss w z)
    (HD : FieldSem M ss D J q w z) (HG : RawSem M D G J q w)
    (HT : ∀ a t,M.bit (pairM M a t) T↔termRule M a t) (t : Bool) :
    Eval M (numEnv M q w (rows M J)) (strEnv M D G T B) (terminalProjection t) := by
  cases t <;> simp only [terminalProjection,V0.lt,V0.iffB,Eval,indexTerm,
    if_false,if_true,pairT_model,evalTerm,push,numEnv,strEnv,Nat.one_ne_zero,startT,endT,offsetT,
    strideT,two,three,idxM,startM,offsetM,endM,strideM,twoM,threeM,suc]
  · intro a ha ha'
    constructor
    · intro hb
      obtain ⟨r,hr,ht,hf⟩ := (terminal_physical A HV ss D G J q w z a hJ ha hpow HD HG).mp ((HT a M.zero).mp hb)
      exact ⟨r,hr.1,hr,ht,hf,raw_end_false A HV ss D G J q w r HG hr⟩
    · rintro ⟨r,hr,hr',ht,hf,he⟩
      exact (HT a M.zero).mpr ((terminal_physical A HV ss D G J q w z a hJ ha hpow HD HG).mpr ⟨r,hr',ht,hf⟩)
  · intro a ha ha'
    constructor
    · intro hb
      exact False.elim ((one_positive A HV ss).2 ((HT a M.one).mp hb).2.symm)
    · rintro ⟨r,hr,hr',ht,hf,he⟩
      exact False.elim (raw_end_false A HV ss D G J q w r HG hr' he)

theorem binary_construct (D G T B : M.Str) (J q w z : M.Num)
    (hJ : M.le M.one J) (hpow : Rel M cnExp ss w z)
    (HD : FieldSem M ss D J q w z) (HG : RawSem M D G J q w)
    (HB : ∀ a b c,M.bit (idxM M a b c) B↔binRule M J a b c) :
    Eval M (numEnv M q w (rows M J)) (strEnv M D G T B) binaryProjection := by
  simp only [binaryProjection,V0.lt,V0.iffB,Eval,indexTerm,pairT_model,evalTerm,push,
    numEnv,strEnv,Nat.one_ne_zero,if_pos,if_false,startT,offsetT,strideT,two,three,
    idxM,startM,offsetM,strideM,twoM,threeM,suc]
  intro a ha ha' b hb hb' c hc hc'
  constructor
  · intro H
    obtain ⟨r,hr,hT,hA,hB,hC⟩ := (binary_physical A HV ss D G J q w z a b c hJ ha hb hc hpow HD HG).mp ((HB a b c).mp H)
    exact ⟨r,hr.1,hr,hT,hA,hB,hC⟩
  · rintro ⟨r,hr,hr',hT,hA,hB,hC⟩
    exact (HB a b c).mpr ((binary_physical A HV ss D G J q w z a b c hJ ha hb hc hpow HD HG).mpr ⟨r,hr',hT,hA,hB,hC⟩)

theorem projection_construct (M : Model) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
    (D G T B : M.Str) (J q w z : M.Num)
    (hJ : M.le M.one J) (hpow : Rel M cnExp ss w z)
    (HD : FieldSem M ss D J q w z) (HG : RawSem M D G J q w)
    (HT : ∀ a t,M.bit (pairM M a t) T↔termRule M a t)
    (HB : ∀ a b c,M.bit (idxM M a b c) B↔binRule M J a b c) :
    Eval M (numEnv M q w (rows M J)) (strEnv M D G T B) projectionMatrix := by
  let A:=basic_facts M HV ss
  exact ⟨terminal_construct A HV ss D G T B J q w z hJ hpow HD HG HT false,
    terminal_construct A HV ss D G T B J q w z hJ hpow HD HG HT true,
    binary_construct A HV ss D G T B J q w z hJ hpow HD HG HB⟩

#print axioms terminal_physical
#print axioms binary_physical
#print axioms terminal_construct
#print axioms binary_construct
#print axioms projection_construct
end ATG.PaperIPumpingProjection1075
