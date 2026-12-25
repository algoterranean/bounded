import PaperIPrefixReverse
/-! Whole-word clause-window coherence and verifier forward/reverse. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PaperI.PrefixVerifier
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixBudget PaperI.PrefixReverse
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical

section Windows
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem rawLiteral_span_codeI (Q : M.Num→M.Num→Prop) (i n p j : M.Num)
    (hLit : RawLiteralI M Q i n p) (hlo : M.le i j) (hhi : M.le j (M.add i (M.add n (nv M 2)))) :
    ∃ code, Q j code∧code≠M.zero∧code≠M.one := by
  obtain ⟨off,he⟩:=(le_difference F H s i j).mp hlo
  by_cases h0 : off=M.zero
  · rw [h0,F.B3] at he
    subst j
    rcases hLit.1 with ⟨_,hs⟩|⟨_,hs⟩
    · exact ⟨nv M 3,hs,nv_ne F 3 0 (by decide),by rw [←nv_one F H s];exact nv_ne F 3 1 (by decide)⟩
    · exact ⟨nv M 2,hs,nv_ne F 2 0 (by decide),by rw [←nv_one F H s];exact nv_ne F 2 1 (by decide)⟩
  · have hoff1 : M.le M.one off := one_le_of_posI F H s off ⟨F.B9 _,Ne.symm h0⟩
    rw [←he] at hhi
    have hoff:=le_cancel_add_left F H s i _ _ hhi
    by_cases hlast : off=M.add n (nv M 2)
    · rw [hlast] at he;subst j
      exact ⟨nv M 5,hLit.2.1,nv_ne F 5 0 (by decide),by rw [←nv_one F H s];exact nv_ne F 5 1 (by decide)⟩
    · have hs : M.le off (suc M n) := by
        apply (F.B11 _ _).mpr
        rw [←slot_widthI F H s n]
        exact ⟨hoff,hlast⟩
      rw [←he]
      exact ⟨nv M 4,hLit.2.2 off hoff1 hs,nv_ne F 4 0 (by decide),by rw [←nv_one F H s];exact nv_ne F 4 1 (by decide)⟩

theorem clause_delimitersI (L : M.Num) (Q : M.Num→M.Num→Prop)
    (h : ClauseGrammarI M L Q) :
    ∃ endp,suc M endp=L∧Q M.zero M.zero∧Q endp M.one∧endp≠M.zero∧
      (∀ j,Q j M.zero→j=M.zero)∧(∀ j,Q j M.one→j=endp) := by
  obtain ⟨hB,endp,hend,hopen,hclose,hcover⟩:=h
  have he : endp≠M.zero := by
    intro hz;rw [hz] at hclose
    exact one_ne_zero F H s (hB.2.2 _ _ _ hclose hopen)
  refine ⟨endp,hend,hopen,hclose,he,?_⟩
  constructor <;> intro j hj
  · rcases hcover j M.zero hj with h|h|⟨i,n,p,hlit,hi,hlo,hhi,he⟩
    · exact h.1
    · exact False.elim (one_ne_zero F H s h.2.symm)
    · obtain ⟨code,hc,h0,h1⟩:=rawLiteral_span_codeI F H s Q i n p j hlit hlo hhi
      exact False.elim (h0 (hB.2.2 _ _ _ hc hj))
  · rcases hcover j M.one hj with h|h|⟨i,n,p,hlit,hi,hlo,hhi,he⟩
    · exact False.elim (one_ne_zero F H s h.2)
    · exact h.1
    · obtain ⟨code,hc,h0,h1⟩:=rawLiteral_span_codeI F H s Q i n p j hlit hlo hhi
      exact False.elim (h1 (hB.2.2 _ _ _ hc hj))

theorem window_length_uniqueI (R : M.Num→M.Num→Prop) (start L K : M.Num)
    (hL : ClauseGrammarI M L (RawWindowCode M R start L))
    (hK : ClauseGrammarI M K (RawWindowCode M R start K)) : L=K := by
  obtain ⟨e,he,ho,hc,hn,_,hclose⟩:=clause_delimitersI F H s L _ hL
  obtain ⟨e',he',ho',hc',hn',_,hclose'⟩:=clause_delimitersI F H s K _ hK
  rcases F.B10 e e' with h|h
  · have heK : strict M e K := by rw [←he'];exact (F.B11 _ _).mp h
    have hEq:=hclose' e ⟨heK,hc.2⟩
    rw [←he,←he',hEq]
  · have heL : strict M e' L := by rw [←he];exact (F.B11 _ _).mp h
    have hEq:=hclose e' ⟨heL,hc'.2⟩
    rw [←he,←he',hEq]

def CanonicalWindowI (M : Model) (rows L start len : M.Num) : Prop :=
  (start=M.zero∧len=nv M 5)∨(start=nv M 5∧len=nv M 6)∨
    ∃ row,strict M row rows∧start=M.add (nv M 11) (M.mul row L)∧len=L

theorem raw_window_canonicalI (W B : M.Num) (d : Nat) (e : Tree M) (Z V : M.Str)
    (hw : MWell W B d e)
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d e Z)
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
      (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z))
    (start len : M.Num)
    (h : ClauseGrammarI M len (RawWindowCode M (GlobalRawCode M V (MTokenCount M (rowsI M B d) (commonLen M (commonU M W B d)))) start len)) :
    CanonicalWindowI M (rowsI M B d) (commonLen M (commonU M W B d)) start len := by
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  let N:=MTokenCount M rows L
  let R:=GlobalRawCode M V N
  have hL:=commonLen_posI F H s U
  have hrows:=all_rows_populatedI F H s W B d e Z hw hz
  have hgram:=physical_rows_grammarI F H s W B d e Z V hw hz hbits
  have hunit : ∀ n:Nat,n≤1→ClauseGrammarI M (nv M (n+5)) (RawWindowCode M R (nv M (5*n)) (nv M (n+5))) := by
    intro n hn
    have hg:=unitLocal_grammarI F H s (nv M n)
    rw [nv_add F] at hg
    exact clause_grammar_congrI F H s _ _ _ (fun j c=>(unit_window_localI F H s D rows L Z V n hn hrows hbits j c).symm) hg
  obtain ⟨endp,hlen,hopen,hclose,hne,hopenuniq,hcloseuniq⟩:=clause_delimitersI F H s len _ h
  have h0 : R start M.zero := by simpa [RawWindowCode,F.B3] using hopen.2
  have hh:=(fullToken_from_bitsI F H s D rows L start M.zero Z V hL hrows hbits h0.1 h0.2.1).mpr h0.2.2
  rcases hh with hu|⟨row,hr,j,hj,he,htok⟩
  · have hs : start=M.zero∨start=nv M 5 := by
      rcases hu with hu|hu|hu|hu|hu|hu|hu|hu|hu|hu|hu
      all_goals first | exact Or.inl hu.1 | exact Or.inr hu.1 | exact False.elim (nv_ne F _ 0 (by decide) hu.2.symm)
    rcases hs with rfl|rfl
    · exact Or.inl ⟨rfl,window_length_uniqueI F H s R M.zero len (nv M 5) h (hunit 0 (by decide))⟩
    · exact Or.inr (Or.inl ⟨rfl,window_length_uniqueI F H s R (nv M 5) len (nv M 6) h (hunit 1 (by decide))⟩)
  · have hraw : PhysicalRowCode M V L row j M.zero := by
      refine ⟨hj,F.B9 _,?_⟩
      rw [←he]
      exact h0.2.2
    obtain ⟨ep,hep,hop,hcl,hne,hoq,hcq⟩:=clause_delimitersI F H s L _ (hgram row hr)
    have hj0:=hoq j hraw
    subst j;rw [F.B3] at he;subst start
    have hcanon:=clause_grammar_congrI F H s _ _ _ (fun j c=>(row_window_exactI F H s rows L row V hr j c).symm) (hgram row hr)
    exact Or.inr (Or.inr ⟨row,hr,rfl,window_length_uniqueI F H s R _ len L h hcanon⟩)
theorem unitLocal_name_exactI (name i n p : M.Num)
    (h : RawLiteralI M (UnitLocalI M name) i n p) : n=name∧p=M.zero := by
  have hQ:=(unitLocal_grammarI F H s name).1
  have hlit : RawLiteralI M (UnitLocalI M name) M.one name M.zero := by
    apply rawLiteral_from_litAt F _ _ _ _ (Or.inl rfl)
    intro off c h;exact Or.inr (Or.inl ⟨off,rfl,h⟩)
  have hp : p=M.zero∨p=M.one := by rcases h.1 with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]
  have hS : UnitLocalI M name i (if p=M.zero then nv M 3 else nv M 2) := by
    rcases h.1 with ⟨rfl,hsign⟩|⟨rfl,hsign⟩
    · simpa using hsign
    · simpa [one_ne_zero F H s] using hsign
  rcases hS with ⟨_,hc⟩|⟨off,hi,hS⟩|⟨_,hc⟩
  · split at hc <;> exact False.elim (nv_ne F _ 0 (by decide) hc)
  · obtain ⟨hoff,hpol⟩:=litAt_sign_inv F H s _ _ _ _ hp hS
    rw [hoff,F.B3] at hi
    subst i
    exact rawLiteral_name_unique F H s _ _ _ _ _ _ hQ.2.2 h hlit
  · rw [←nv_one F H s] at hc
    split at hc <;> exact False.elim (nv_ne F _ 1 (by decide) hc)

theorem physical_to_global_verifierI (W B : M.Num) (d : Nat) (e : Tree M) (Z V A : M.Str)
    (hw : MWell W B d e)
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d e Z)
    (hV : M.length V=suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
      (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z))
    (hA : M.length A=suc M (M.add (M.add W (mspan M B d)) (nv M 2)))
    (h0 : ¬M.bit M.zero A) (h1 : ¬M.bit M.one A)
    (hrows : ∀ row,strict M row (rowsI M B d)→RawHitI M (PhysicalRowCode M V (commonLen M (commonU M W B d)) row) (fun i=>M.bit i A)) :
    GlobalRawVerifier M V A (MTokenCount M (rowsI M B d) (commonLen M (commonU M W B d))) := by
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  let N:=MTokenCount M rows L
  let R:=GlobalRawCode M V N
  let top:=suc M (M.add W (mspan M B d))
  have htop : M.le M.one top := one_le_of_posI F H s _ ((F.B11 _ _).mp (F.B9 _))
  have hA' : M.length A=suc M (suc M top) := by rw [hA,slot_widthI F H s]
  have huni:=all_rows_populatedI F H s W B d e Z hw hz
  have hgram:=physical_rows_grammarI F H s W B d e Z V hw hz hbits
  obtain ⟨hmax,⟨i,hwit⟩⟩:=physical_rows_exact_widthI F H s W B d e Z V hw hz hbits
  have hu : ∀ n:Nat,n≤1→∀ i k p,RawLiteralI M (RawWindowCode M R (nv M (5*n)) (nv M (n+5))) i k p→M.le k top := by
    intro n hn i k p h
    have he:=unit_window_localI F H s D rows L Z V n hn huni hbits
    have h':=unitLocal_name_exactI F H s (nv M n) i k p (rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mp h) h)
    rw [h'.1]
    exact le_trans F H s _ _ _ (by rw [←nv_one F H s];exact nv_le F n 1 hn) htop
  refine ⟨hV,F.L2 _ _ hV.symm,emitted_global_grammarI F H s W B d e Z V hw hz hbits,top,hA',F.L2 _ _ hA'.symm,?_,?_,?_⟩
  · intro start len hg i k p h
    rcases raw_window_canonicalI F H s W B d e Z V hw hz hbits start len hg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨row,hr,rfl,rfl⟩
    · exact hu 0 (by decide) i k p h
    · exact hu 1 (by decide) i k p h
    · have he:=row_window_exactI F H s rows L row V hr
      exact hmax row hr i k p (rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mp h) h)
  · let row:=suc M (realRowsI M B d)
    have hr:=final_row_insideI F H s B d
    have he:=row_window_exactI F H s rows L row V hr
    have hg:=clause_grammar_congrI F H s L _ _ (fun j c=>(he j c).symm) (hgram row hr)
    exact ⟨M.add (nv M 11) (M.mul row L),L,i,M.one,hg,rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mpr h) hwit⟩
  · intro start len hg
    rcases raw_window_canonicalI F H s W B d e Z V hw hz hbits start len hg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨row,hr,rfl,rfl⟩
    · have he:=unit_window_localI F H s D rows L Z V 0 (by decide) huni hbits
      obtain ⟨i,n,p,h,hs⟩:=(unitLocal_hitI F H s M.zero (fun i=>M.bit i A)).mpr h0
      exact ⟨i,n,p,rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mpr h) h,hs⟩
    · have he:=unit_window_localI F H s D rows L Z V 1 (by decide) huni hbits
      obtain ⟨i,n,p,h,hs⟩:=(unitLocal_hitI F H s (nv M 1) (fun i=>M.bit i A)).mpr (by rwa [nv_one F H s])
      exact ⟨i,n,p,rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mpr h) h,hs⟩
    · have he:=row_window_exactI F H s rows L row V hr
      obtain ⟨i,n,p,h,hs⟩:=hrows row hr
      exact ⟨i,n,p,rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mpr h) h,hs⟩

/-- Fixed bounded syntax application, using the existing kernel-checked
capture-avoiding substitution in the old two-sorted language. -/
def appP (p : Formula) (args : List E) : P := fun d=>
  subBound (fun i=>(args.map (fun a=>a d))[i]?.getD .zero) id p

omit F H s in
theorem eval_appP (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (p : Formula) (args : List E) :
    Eval M n s (appP p args d)↔
      Eval M (fun i=>evalTerm M n s ((args.map (fun a=>a d))[i]?.getD .zero)) s p :=
  eval_subBound M p _ id n s

omit F H s in
theorem eval_allP (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (b : E) (p : E→P) :
    Eval M n s (NativeFormula.all b p d)↔∀ i,M.le i (V M n s d b)→Eval M (push i n) s (p (boundVar d) (d+1)) := Iff.rfl
omit F H s in
theorem eval_impP (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (p q : P) :
    Eval M n s (NativeFormula.imp p q d)↔(Eval M n s (p d)→Eval M n s (q d)) := Iff.rfl
omit F H s in
theorem eval_iffP (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (p q : P) :
    Eval M n s (NativeFormula.iff p q d)↔(Eval M n s (p d)↔Eval M n s (q d)) :=
  ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

def rawTokenFormula : Formula :=
  (conj (lt (free 1) (free 0))
    (conj (le (free 2) (N 5))
      (NativeFormula.all (N 2) fun off=>NativeFormula.iff
        (bit (plus (times (N 3) (free 1)) off) 0)
        (tokenBitRel (free 2) off)))) 0

theorem rawToken_formula_semI (n : NEnv M) :
    Eval M n s rawTokenFormula↔GlobalRawCode M (s 0) (n 0) (n 1) (n 2) := by
  simp only [rawTokenFormula,eval_conj,eval_ltI,eval_leE,eval_allP,eval_iffP,eval_bitE,tokenBit_semI,
    mval_plus,mval_times,mval_N,shift_stable (stable_free _ _),
    val_boundVar,val_free,Nat.zero_add,GlobalRawCode,RawCodeI]

def rawTokenP (N j c : E) : P := appP rawTokenFormula [N,j,c]

theorem rawTokenP_semI (n : NEnv M) (d : Nat) (N j c : E) :
    Eval M n s (rawTokenP N j c d)↔GlobalRawCode M (s 0) (V M n s d N) (V M n s d j) (V M n s d c) := by
  rw [rawTokenP,eval_appP,rawToken_formula_semI F H s]
  rfl

def rawWindowP (N start L j c : E) : P :=
  conj (lt j L) (rawTokenP N (plus start j) c)
theorem rawWindowP_semI (n : NEnv M) (d : Nat) (N start L j c : E) :
    Eval M n s (rawWindowP N start L j c d)↔
      RawWindowCode M (GlobalRawCode M (s 0) (V M n s d N)) (V M n s d start) (V M n s d L) (V M n s d j) (V M n s d c) := by
  simp only [rawWindowP,eval_conj,eval_ltI,rawTokenP_semI F H s,mval_plus,RawWindowCode]

def rawLiteralFormula : Formula :=
  let Q:=rawWindowP (free 0) (free 1) (free 2)
  let i:=free 3
  let name:=free 4
  let pol:=free 5
  (conj (disj (conj (eq pol zero) (Q i (N 3))) (conj (eq pol one) (Q i (N 2))))
    (conj (Q (plus i (plus name (N 2))) (N 5))
      (NativeFormula.all (succ name) fun off=>NativeFormula.imp (le one off)
        (Q (plus i off) (N 4))))) 0

theorem rawLiteral_formula_semI (n : NEnv M) :
    Eval M n s rawLiteralFormula↔RawLiteralI M
      (RawWindowCode M (GlobalRawCode M (s 0) (n 0)) (n 1) (n 2))
      (n 3) (n 4) (n 5) := by
  simp only [rawLiteralFormula,eval_conj,eval_disj,eval_eqE,eval_allP,eval_impP,eval_leE,
    rawWindowP_semI F H s,mval_plus,mval_succ,mval_N,mval_zero,mval_one,shift_stable (stable_free _ _),val_boundVar,
    val_free,Nat.zero_add,RawLiteralI]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h i hlo hhi=>h i hhi hlo,fun h i hhi hlo=>h i hlo hhi⟩)

def rawLiteralP (N start L i name pol : E) : P :=
  appP rawLiteralFormula [N,start,L,i,name,pol]
theorem rawLiteralP_semI (n : NEnv M) (d : Nat) (N start L i name pol : E) :
    Eval M n s (rawLiteralP N start L i name pol d)↔RawLiteralI M
      (RawWindowCode M (GlobalRawCode M (s 0) (V M n s d N)) (V M n s d start) (V M n s d L))
      (V M n s d i) (V M n s d name) (V M n s d pol) := by
  rw [rawLiteralP,eval_appP,rawLiteral_formula_semI F H s]
  rfl

theorem rawWindow_boundsI (N start L j c : M.Num) (h : RawWindowCode M (GlobalRawCode M (s 0) N) start L j c) :
    strict M j L∧M.le c (nv M 5) := ⟨h.1,h.2.2.1⟩

theorem rawWindow_uniqueI (N start L j c c' : M.Num)
    (h : RawWindowCode M (GlobalRawCode M (s 0) N) start L j c)
    (h' : RawWindowCode M (GlobalRawCode M (s 0) N) start L j c') : c=c' :=
  rawCode_uniqueI F H s (s 0) _ c c' h.2.2.1 h'.2.2.1 h.2.2.2 h'.2.2.2

theorem rawLiteral_boundsI (N start L i name p : M.Num)
    (h : RawLiteralI M (RawWindowCode M (GlobalRawCode M (s 0) N) start L) i name p) :
    M.le i L∧M.le name L∧M.le p M.one := by
  have hterm:=h.2.1.1.1
  have hi:=F.B8 i (M.add name (nv M 2))
  have hn : M.le name (M.add i (M.add name (nv M 2))) := by
    apply le_trans F H s _ (M.add name (nv M 2)) _ (F.B8 _ _)
    rw [add_comm F H s i _];exact F.B8 _ _
  refine ⟨le_trans F H s _ _ _ hi hterm,le_trans F H s _ _ _ hn hterm,?_⟩
  rcases h.1 with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact F.B9 _
  · exact le_refl F _

def partFormula : Formula :=
  let Nn:=free 0;let start:=free 1;let L:=free 2;let ep:=free 3;let j:=free 4;let c:=free 5
  (disj (conj (eq j zero) (eq c zero))
    (disj (conj (eq j ep) (eq c one))
      (existsN L fun i=>existsN L fun name=>existsN one fun pol=>
        conj (rawLiteralP Nn start L i name pol)
          (conj (lt zero i) (conj (le i j)
            (conj (le j (plus i (plus name (N 2)))) (lt (plus i (plus name (N 2))) ep))))))) 0

def PartOK (M : Model) (Q : M.Num→M.Num→Prop) (ep j c : M.Num) : Prop :=
  (j=M.zero∧c=M.zero)∨(j=ep∧c=M.one)∨
  ∃ i name pol,RawLiteralI M Q i name pol∧strict M M.zero i∧M.le i j∧
    M.le j (M.add i (M.add name (nv M 2)))∧strict M (M.add i (M.add name (nv M 2))) ep

theorem partFormula_semI (n : NEnv M) :
    Eval M n s partFormula↔PartOK M (RawWindowCode M (GlobalRawCode M (s 0) (n 0)) (n 1) (n 2)) (n 3) (n 4) (n 5) := by
  simp only [partFormula,PartOK,eval_disj,eval_conj,eval_eqE,eval_ex,eval_ltI,eval_leE,rawLiteralP_semI F H s,
    mval_plus,mval_N,mval_zero,mval_one,shift_stable (stable_free _ _),stable_vals_2 (stable_free _ _),stable_vals_3 (stable_free _ _),
    stable_vals_2 (stable_boundVar _),shift_stable (stable_boundVar _),val_boundVar,val_free,Nat.zero_add]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,_,name,_,pol,_,h⟩;exact ⟨i,name,pol,h⟩
  · rintro ⟨i,name,pol,h⟩
    obtain ⟨hi,hn,hp⟩:=rawLiteral_boundsI F H s (n 0) (n 1) (n 2) i name pol h.1
    exact ⟨i,hi,name,hn,pol,hp,h⟩

def partP (N start L ep j c : E) : P :=
  appP partFormula [N,start,L,ep,j,c]
theorem partP_semI (n : NEnv M) (d : Nat) (N start L ep j c : E) :
    Eval M n s (partP N start L ep j c d)↔PartOK M
      (RawWindowCode M (GlobalRawCode M (s 0) (V M n s d N)) (V M n s d start) (V M n s d L))
      (V M n s d ep) (V M n s d j) (V M n s d c) := by
  rw [partP,eval_appP,partFormula_semI F H s]
  rfl

def clauseFormula : Formula :=
  let Nn:=free 0;let start:=free 1;let L:=free 2
  let Q:=rawWindowP Nn start L
  (conj (NativeFormula.all L fun j=>NativeFormula.imp (lt j L) (existsN (N 5) fun c=>Q j c))
    (existsN L fun ep=>conj (eq (succ ep) L)
      (conj (Q zero zero) (conj (Q ep one)
        (NativeFormula.all L fun j=>NativeFormula.all (N 5) fun c=>
          NativeFormula.imp (Q j c) (partP Nn start L ep j c)))))) 0

theorem clauseFormula_semI (n : NEnv M) :
    Eval M n s clauseFormula↔ClauseGrammarI M (n 2)
      (RawWindowCode M (GlobalRawCode M (s 0) (n 0)) (n 1) (n 2)) := by
  simp only [clauseFormula,eval_conj,eval_allP,eval_impP,eval_ltI,eval_ex,eval_eqE,rawWindowP_semI F H s,partP_semI F H s,
    mval_N,mval_zero,mval_one,mval_succ,shift_stable (stable_free _ _),stable_vals_2 (stable_free _ _),stable_vals_3 (stable_free _ _),
    shift_stable (stable_boundVar _),stable_vals_2 (stable_boundVar _),val_boundVar,val_free,Nat.zero_add]
  let Q:=RawWindowCode M (GlobalRawCode M (s 0) (n 0)) (n 1) (n 2)
  constructor
  · rintro ⟨htot,ep,hep,hL,ho,hc,hpart⟩
    refine ⟨⟨fun j c h=>⟨F.B9 _,by simpa [zero_add F H s] using h.1⟩,
      fun j hlo hhi=>by
        rw [zero_add F H s] at hhi
        obtain ⟨c,hc,h⟩:=htot j hhi.1 hhi
        exact ⟨c,h⟩,
      fun j c c' h h'=>rawWindow_uniqueI F H s (n 0) (n 1) (n 2) j c c' h h'⟩,
      ep,hL,ho,hc,?_⟩
    intro j c h
    exact hpart j h.1.1 c h.2.2.1 h
  · rintro ⟨hB,ep,hL,ho,hc,hpart⟩
    refine ⟨?_,ep,?_,hL,ho,hc,?_⟩
    · intro j hj hj'
      obtain ⟨c,hc⟩:=hB.2.1 j (F.B9 _) (by simpa [zero_add F H s] using hj')
      exact ⟨c,hc.2.2.1,hc⟩
    · rw [←hL];exact le_suc F _ _ (le_refl F _)
    · intro j hj c hc h
      exact hpart _ _ h

def clauseP (N start L : E) : P := appP clauseFormula [N,start,L]
theorem clauseP_semI (n : NEnv M) (d : Nat) (N start L : E) :
    Eval M n s (clauseP N start L d)↔ClauseGrammarI M (V M n s d L)
      (RawWindowCode M (GlobalRawCode M (s 0) (V M n s d N)) (V M n s d start) (V M n s d L)) := by
  rw [clauseP,eval_appP,clauseFormula_semI F H s]
  rfl

theorem clauseWindow_boundsI (N start L : M.Num)
    (h : ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M (s 0) N) start L)) :
    M.le start N∧M.le L N∧M.le (M.add start L) N := by
  obtain ⟨ep,he,ho,hc,hne,_,_⟩:=clause_delimitersI F H s L _ h
  have hstart : strict M start N := by simpa [F.B3] using ho.2.1
  have hend:=suc_le_of_strict F _ _ hc.2.1
  have hh : M.add start L=suc M (M.add start ep) := by rw [←he,F.B4]
  have hbound : M.le (M.add start L) N := hh.symm ▸ hend
  have hL : M.le L (M.add start L) := by rw [add_comm F H s];exact F.B8 _ _
  exact ⟨hstart.1,le_trans F H s _ _ _ hL hbound,hbound⟩

def grammarFormula : Formula :=
  let Nn:=free 0
  (conj (NativeFormula.all Nn fun j=>NativeFormula.imp (lt j Nn)
      (existsN (N 5) fun c=>rawTokenP Nn j c))
    (NativeFormula.all Nn fun j=>NativeFormula.imp (lt j Nn)
      (existsN Nn fun start=>existsN Nn fun L=>
        conj (lt zero L) (conj (le start j)
          (conj (lt j (plus start L)) (conj (le (plus start L) Nn) (clauseP Nn start L))))))) 0

theorem grammarFormula_semI (n : NEnv M) :
    Eval M n s grammarFormula↔GlobalRawGrammar M (GlobalRawCode M (s 0) (n 0)) (n 0) := by
  simp only [grammarFormula,eval_conj,eval_allP,eval_impP,eval_ltI,eval_leE,eval_ex,rawTokenP_semI F H s,clauseP_semI F H s,
    mval_plus,mval_zero,mval_N,shift_stable (stable_free _ _),stable_vals_2 (stable_free _ _),stable_vals_3 (stable_free _ _),
    shift_stable (stable_boundVar _),stable_vals_2 (stable_boundVar _),val_boundVar,val_free,Nat.zero_add]
  constructor
  · rintro ⟨htot,hgram⟩
    refine ⟨⟨fun j c h=>⟨F.B9 _,by simpa [zero_add F H s] using h.1⟩,
      fun j hlo hhi=>by
        rw [zero_add F H s] at hhi
        obtain ⟨c,hc,h⟩:=htot j hhi.1 hhi
        exact ⟨c,h⟩,
      fun j c c' h h'=>rawCode_uniqueI F H s (s 0) j c c' h.2.1 h'.2.1 h.2.2 h'.2.2⟩,?_⟩
    intro j hj
    obtain ⟨start,_,L,_,h⟩:=hgram j hj.1 hj
    exact ⟨start,L,h⟩
  · rintro ⟨hB,hgram⟩
    refine ⟨?_,?_⟩
    · intro j hj hj'
      obtain ⟨c,hc⟩:=hB.2.1 j (F.B9 _) (by simpa [zero_add F H s] using hj')
      exact ⟨c,hc.2.1,hc⟩
    · intro j hj hj'
      obtain ⟨start,L,hl,hlo,hhi,hbound,hgram⟩:=hgram j hj'
      obtain ⟨hs,hL,_⟩:=clauseWindow_boundsI F H s (n 0) start L hgram
      exact ⟨start,hs,L,hL,hl,hlo,hhi,hbound,hgram⟩

def grammarP (Nn : E) : P := appP grammarFormula [Nn]
theorem grammarP_semI (n : NEnv M) (d : Nat) (Nn : E) :
    Eval M n s (grammarP Nn d)↔GlobalRawGrammar M (GlobalRawCode M (s 0) (V M n s d Nn)) (V M n s d Nn) := by
  rw [grammarP,eval_appP,grammarFormula_semI F H s]
  rfl

def widthFormula : Formula :=
  let Nn:=free 0;let cap:=free 1
  (NativeFormula.all Nn fun start=>NativeFormula.all Nn fun L=>NativeFormula.imp (clauseP Nn start L)
    (NativeFormula.all Nn fun i=>NativeFormula.all Nn fun name=>NativeFormula.all one fun pol=>
      NativeFormula.imp (rawLiteralP Nn start L i name pol) (le name cap))) 0

theorem widthFormula_semI (n : NEnv M) :
    Eval M n s widthFormula↔
      ∀ start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M (s 0) (n 0)) start L)→
        ∀ i name pol,RawLiteralI M (RawWindowCode M (GlobalRawCode M (s 0) (n 0)) start L) i name pol→M.le name (n 1) := by
  simp only [widthFormula,eval_allP,eval_impP,eval_leE,clauseP_semI F H s,rawLiteralP_semI F H s,mval_one,
    shift_stable (stable_free _ _),stable_vals_2 (stable_free _ _),stable_vals_3 (stable_free _ _),
    stable_vals_4 (stable_free _ _),stable_vals_5 (stable_free _ _),
    shift_stable (stable_boundVar _),stable_vals_2 (stable_boundVar _),stable_vals_3 (stable_boundVar _),stable_vals_4 (stable_boundVar _),
    val_boundVar,val_free,Nat.zero_add]
  constructor
  · intro h start L hc i name pol hl
    obtain ⟨hs,hL,_⟩:=clauseWindow_boundsI F H s (n 0) start L hc
    obtain ⟨hi,hn,hp⟩:=rawLiteral_boundsI F H s (n 0) start L i name pol hl
    exact h start hs L hL hc i (le_trans F H s _ _ _ hi hL) name (le_trans F H s _ _ _ hn hL) pol hp hl
  · intro h start hs L hL hc i hi name hn pol hp hl
    exact h start L hc i name pol hl

def widthP (Nn cap : E) : P := appP widthFormula [Nn,cap]
theorem widthP_semI (n : NEnv M) (d : Nat) (Nn cap : E) :
    Eval M n s (widthP Nn cap d)↔
      ∀ start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M (s 0) (V M n s d Nn)) start L)→
        ∀ i name pol,RawLiteralI M (RawWindowCode M (GlobalRawCode M (s 0) (V M n s d Nn)) start L) i name pol→M.le name (V M n s d cap) := by
  rw [widthP,eval_appP,widthFormula_semI F H s]
  rfl

def maxWitnessFormula : Formula :=
  let Nn:=free 0;let cap:=free 1
  (existsN Nn fun start=>existsN Nn fun L=>existsN Nn fun i=>existsN one fun pol=>
    conj (clauseP Nn start L) (rawLiteralP Nn start L i cap pol)) 0

theorem maxWitnessFormula_semI (n : NEnv M) :
    Eval M n s maxWitnessFormula↔
      ∃ start L i pol,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M (s 0) (n 0)) start L)∧
        RawLiteralI M (RawWindowCode M (GlobalRawCode M (s 0) (n 0)) start L) i (n 1) pol := by
  simp only [maxWitnessFormula,eval_ex,eval_conj,clauseP_semI F H s,rawLiteralP_semI F H s,mval_one,
    shift_stable (stable_free _ _),stable_vals_2 (stable_free _ _),stable_vals_3 (stable_free _ _),stable_vals_4 (stable_free _ _),
    shift_stable (stable_boundVar _),stable_vals_2 (stable_boundVar _),stable_vals_3 (stable_boundVar _),val_boundVar,val_free,Nat.zero_add]
  constructor
  · rintro ⟨start,_,L,_,i,_,pol,_,h⟩;exact ⟨start,L,i,pol,h⟩
  · rintro ⟨start,L,i,pol,hc,hl⟩
    obtain ⟨hs,hL,_⟩:=clauseWindow_boundsI F H s (n 0) start L hc
    obtain ⟨hi,hn,hp⟩:=rawLiteral_boundsI F H s (n 0) start L i (n 1) pol hl
    exact ⟨start,hs,L,hL,i,le_trans F H s _ _ _ hi hL,pol,hp,hc,hl⟩

def maxWitnessP (Nn cap : E) : P := appP maxWitnessFormula [Nn,cap]
theorem maxWitnessP_semI (n : NEnv M) (d : Nat) (Nn cap : E) :
    Eval M n s (maxWitnessP Nn cap d)↔
      ∃ start L i pol,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M (s 0) (V M n s d Nn)) start L)∧
        RawLiteralI M (RawWindowCode M (GlobalRawCode M (s 0) (V M n s d Nn)) start L) i (V M n s d cap) pol := by
  rw [maxWitnessP,eval_appP,maxWitnessFormula_semI F H s]
  rfl

def everyClauseSatFormula : Formula :=
  let Nn:=free 0
  (NativeFormula.all Nn fun start=>NativeFormula.all Nn fun L=>NativeFormula.imp (clauseP Nn start L)
    (existsN Nn fun i=>existsN Nn fun name=>existsN one fun pol=>
      conj (rawLiteralP Nn start L i name pol) (NativeFormula.iff (bit name 1) (eq pol one)))) 0

theorem everyClauseSatFormula_semI (n : NEnv M) :
    Eval M n s everyClauseSatFormula↔
      ∀ start L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M (s 0) (n 0)) start L)→
        RawHitI M (RawWindowCode M (GlobalRawCode M (s 0) (n 0)) start L) (fun i=>M.bit i (s 1)) := by
  simp only [everyClauseSatFormula,eval_allP,eval_impP,eval_ex,eval_conj,eval_iffP,eval_bitE,eval_eqE,
    clauseP_semI F H s,rawLiteralP_semI F H s,mval_one,
    shift_stable (stable_free _ _),stable_vals_2 (stable_free _ _),stable_vals_3 (stable_free _ _),
    stable_vals_4 (stable_free _ _),stable_vals_5 (stable_free _ _),
    shift_stable (stable_boundVar _),stable_vals_2 (stable_boundVar _),stable_vals_3 (stable_boundVar _),stable_vals_4 (stable_boundVar _),
    val_boundVar,val_free,Nat.zero_add,RawHitI]
  constructor
  · intro h start L hc
    obtain ⟨hs,hL,_⟩:=clauseWindow_boundsI F H s (n 0) start L hc
    obtain ⟨i,_,name,_,pol,_,hl,hv⟩:=h start hs L hL hc
    exact ⟨i,name,pol,hl,hv⟩
  · intro h start hs L hL hc
    obtain ⟨i,name,pol,hl,hv⟩:=h start L hc
    obtain ⟨hi,hn,hp⟩:=rawLiteral_boundsI F H s (n 0) start L i name pol hl
    exact ⟨i,le_trans F H s _ _ _ hi hL,name,le_trans F H s _ _ _ hn hL,pol,hp,hl,hv⟩

def everyClauseSatP (Nn : E) : P := appP everyClauseSatFormula [Nn]
theorem everyClauseSatP_semI (n : NEnv M) (d : Nat) (Nn : E) :
    Eval M n s (everyClauseSatP Nn d)↔∀ start L,
      ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M (s 0) (V M n s d Nn)) start L)→
      RawHitI M (RawWindowCode M (GlobalRawCode M (s 0) (V M n s d Nn)) start L) (fun i=>M.bit i (s 1)) := by
  rw [everyClauseSatP,eval_appP,everyClauseSatFormula_semI F H s]
  rfl

/-- Concrete bounded old-language formula for the raw marked CNF verifier,
with one numeric parameter for the raw token count. All auxiliary number
quantifiers have explicit old-language polynomial bounds. -/
def globalVerifierNFormula : Formula :=
  let Nn:=free 0
  let marker:=times (N 3) Nn
  (conj (eq (len 0) (succ marker))
    (conj (bit marker 0) (conj (grammarP Nn)
      (existsN Nn fun cap=>
        conj (eq (len 1) (succ (succ cap))) (conj (bit (succ cap) 1)
          (conj (widthP Nn cap) (conj (maxWitnessP Nn cap) (everyClauseSatP Nn)))))))) 0

theorem mval_lenI (M : Model) (n : NEnv M) (s : SEnv M) (d j : Nat) :
    V M n s d (len j)=M.length (s j) := rfl

theorem globalVerifierNFormula_semI (n : NEnv M) :
    Eval M n s globalVerifierNFormula↔GlobalRawVerifier M (s 0) (s 1) (n 0) := by
  simp only [globalVerifierNFormula,GlobalRawVerifier,eval_conj,eval_eqE,eval_bitE,eval_ex,
    grammarP_semI F H s,widthP_semI F H s,maxWitnessP_semI F H s,everyClauseSatP_semI F H s,
    mval_times,mval_N,mval_succ,mval_lenI,shift_stable (stable_free _ _),val_boundVar,val_free,Nat.zero_add]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨cap,_,h⟩;exact ⟨cap,h⟩
  · rintro ⟨cap,hA,hmark,hwidth,⟨start,L,i,p,hc,hl⟩,hsat⟩
    obtain ⟨_,hL,_⟩:=clauseWindow_boundsI F H s (n 0) start L hc
    obtain ⟨_,hcap,_⟩:=rawLiteral_boundsI F H s (n 0) start L i cap p hl
    exact ⟨cap,le_trans F H s _ _ _ hcap hL,hA,hmark,hwidth,⟨start,L,i,p,hc,hl⟩,hsat⟩

/-- No free numbers at all: the actual raw verifier reads only the two
marked input strings and acquires the token count by bounded existence. -/
def actualRawVerifierFormula : Formula :=
  (existsN (len 0) fun Nn=>appP globalVerifierNFormula [Nn]) 0

theorem actualRawVerifierFormula_semI (n : NEnv M) :
    Eval M n s actualRawVerifierFormula↔∃ Nn,GlobalRawVerifier M (s 0) (s 1) Nn := by
  simp only [actualRawVerifierFormula,eval_ex,mval_lenI,eval_appP,globalVerifierNFormula_semI F H s]
  constructor
  · rintro ⟨Nn,hN,h⟩;exact ⟨Nn,h⟩
  · rintro ⟨Nn,h⟩
    have hN : M.le Nn (M.length (s 0)) := by
      rw [h.1]
      have h3 : M.le M.one (nv M 3) := by rw [←nv_one F H s];exact nv_le F 1 3 (by decide)
      have hmul:=mul_mono F H s M.one (nv M 3) Nn h3
      rw [mul_comm F H s M.one Nn,mul_oneI F H s] at hmul
      exact le_trans F H s _ _ _ hmul (le_suc F _ _ (le_refl F _))
    exact ⟨Nn,hN,h⟩

theorem globalVerifierN_uniqueI (V A : M.Str) (N N' : M.Num)
    (h : GlobalRawVerifier M V A N) (h' : GlobalRawVerifier M V A N') : N=N' := by
  have hh:=F.B2 _ _ (h.1.symm.trans h'.1)
  have hp : strict M M.zero (nv M 3):=nv_strict F 0 3 (by decide)
  rw [mul_comm F H s (nv M 3) N,mul_comm F H s (nv M 3) N'] at hh
  have he : M.add (M.mul N (nv M 3)) M.zero=M.add (M.mul N' (nv M 3)) M.zero := by rw [F.B3,F.B3,hh]
  exact (rect_unique_general F H s N N' M.zero M.zero _ hp hp he).1

/-- The compiled unknown-trace input slots depend on the declared length
and static inputs, never on the string currently occupying slot 1. -/
theorem mterm_replace_traceI (ν : NEnv M) (W : M.Num) (T : M.Str) (t : NTerm) :
    mterm M ν W (replaceTrace M s T) t=mterm M ν W s t := by
  induction t with
  | var|zero|one=>rfl
  | add a b ih ih'|mul a b ih ih'=>simp only [mterm,ih,ih']
  | length i=>by_cases hi : i=1 <;> simp [mterm,replaceTrace,hi]

theorem expandM_replace_traceI (ν : NEnv M) (W : M.Num) (T : M.Str) (p : Formula) :
    expandM M ν W (replaceTrace M s T) p=expandM M ν W s p := by
  induction p generalizing ν with
  | falsum|truth|strEq=>rfl
  | eq a b|le a b=>simp only [expandM,mterm_replace_traceI F H s]
  | bit t i=>
    simp only [expandM,mterm_replace_traceI F H s]
    by_cases hi : i=1 <;> simp [hi,replaceTrace]
  | not p ih=>simp only [expandM,ih]
  | and p q ih ih'|or p q ih ih'|implies p q ih ih'=>simp only [expandM,ih,ih']
  | allLE t p ih|someLE t p ih=>simp only [expandM,mterm_replace_traceI F H s,ih]

def rawInputs (M : Model) (V A : M.Str) : SEnv M := fun i=>if i=0 then V else A

theorem rawInputs0 (V A : M.Str) : rawInputs M V A 0=V := rfl
theorem rawInputs1 (V A : M.Str) : rawInputs M V A 1=A := rfl

theorem token_count_from_lengthI (V : M.Str) (N N' : M.Num)
    (h : M.length V=suc M (M.mul (nv M 3) N))
    (h' : M.length V=suc M (M.mul (nv M 3) N')) : N=N' := by
  have hh:=F.B2 _ _ (h.symm.trans h')
  have hp : strict M M.zero (nv M 3):=nv_strict F 0 3 (by decide)
  rw [mul_comm F H s (nv M 3) N,mul_comm F H s (nv M 3) N'] at hh
  have he : M.add (M.mul N (nv M 3)) M.zero=M.add (M.mul N' (nv M 3)) M.zero := by rw [F.B3,F.B3,hh]
  exact (rect_unique_general F H s N N' M.zero M.zero _ hp hp he).1

/-- The actual raw formula word is fixed independently of the unknown
trace. Satisfiability of the two-string old-language verifier on that
same word is equivalent to existence of an actual marked native trace. -/
theorem fixed_native_raw_bridgeI (k : PaperI.Native.Kind) (ν : NEnv M) (W B : M.Num)
    (Z V : M.Str)
    (hw : MWell W B (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k))
       (expandM M ν W s (PaperI.RankFormula.validNativeTraceFormula k)))
    (hz : let p:=PaperI.RankFormula.validNativeTraceFormula k; let d:=formulaDepth p
      PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W s p) Z)
    (hV : let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)
      M.length V=suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))
    (hbits : let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k); let U:=commonU M W B d
      ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M U)))→
       (M.bit j V↔MEmitBit M (commonD M U) (rowsI M B d) (commonLen M U) j Z)) :
    (∃ A : M.Str,Eval M ν (rawInputs M V A) actualRawVerifierFormula)↔
    (∃ T : M.Str,M.length T=W∧Eval M ν (replaceTrace M s T) (PaperI.RankFormula.validNativeTraceFormula k)) := by
  let p:=PaperI.RankFormula.validNativeTraceFormula k
  let d:=formulaDepth p
  let e:=expandM M ν W s p
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  let Nn:=MTokenCount M rows L
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨N',h⟩:=(actualRawVerifierFormula_semI F H (rawInputs M V A) ν).mp hA
    change GlobalRawVerifier M V A N' at h
    have he:=token_count_from_lengthI F H s V Nn N' hV h.1
    subst N'
    obtain ⟨T,hT,_,hEval⟩:=native_global_raw_reverseI F H s k ν W B Z V A hw hz hbits h
    exact ⟨T,hT,hEval⟩
  · rintro ⟨T,hT,hEval⟩
    let s':=replaceTrace M s T
    let ν':=ν
    have hlen : M.length (s' 1)=W := hT
    have he : expandM M ν (M.length (s' 1)) s' p=e := by
      rw [hlen];exact expandM_replace_traceI F H s ν W T p
    have hw' : MWell (M.length (s' 1)) B d (expandM M ν (M.length (s' 1)) s' p) := by rw [hlen,expandM_replace_traceI F H s];exact hw
    obtain ⟨A,hA,h0,h1,hshift,hslots,hroot⟩:=represented_native_slots_assignment M H ν s' B k hw'
    change M.length A=suc M (M.add (M.add (M.length (s' 1)) (mspan M B d)) (nv M 2)) at hA
    change MSlotsCheck M (M.length (s' 1)) B (M.length (s' 1)) d (expandM M ν (M.length (s' 1)) s' p) (fun i=>M.bit i A) at hslots
    change (M.bit (M.add (M.length (s' 1)) (nv M 2)) A↔Eval M ν s' p) at hroot
    rw [he,hlen] at hslots
    rw [hlen] at hroot hA
    have hrtrue:=hroot.mpr hEval
    have hrows : ∀ row,strict M row rows→RawHitI M (PhysicalRowCode M V L row) (fun i=>M.bit i A) := by
      intro row hr
      obtain ⟨r,hchoice,hsmall,u,a,b,ha,hcap,hfield⟩:=rowRecord_commonI F H s W B row d e hw hr
      have hrowtok:=rowToken_populatedI F H s W B D L row d e Z hz hr r a b hcap hfield
      have hpop:=all_rows_populatedI F H s W B d e Z hw hz
      exact (physical_raw_clause_satI F H s D rows L row Z V A r u a b (commonLen_posI F H s U)
        hpop hbits hr ha hsmall.hp hsmall.pol hrowtok h0 h1).mpr
          (rowChoice_satI F H s W B D row d e r _ h0 hslots hrtrue hchoice)
    have hg:=physical_to_global_verifierI F H s W B d e Z V A hw hz hV hbits hA h0 h1 hrows
    exact ⟨A,(actualRawVerifierFormula_semI F H (rawInputs M V A) ν).mpr ⟨Nn,hg⟩⟩

/-- Complete common polynomial raw-word compiler in every V0 model.
The actual marked CNF and its descriptor table exist without an input
trace or a satisfying assignment. The result is the literal verifier
equivalence for the emitted raw word. -/
theorem prefix_raw_compilerI (p : Formula) (hp : NoSE p=true) (S W q w m t : M.Num)
    (hS : M.le (nv M 2) S) (hW : M.le W S) (hq : M.le q S) (hw : M.le w S)
    (hm : M.le m S) (ht : M.le t S) (hs : ∀ j,M.le (M.length (s j)) S) :
    let ν : NEnv M:=fun i=>if i=0 then q else if i=1 then w else if i=2 then m else t
    let d:=formulaDepth p
    let B:=mpow M S (fanDegree p)
    let U:=commonU M W B d
    let L:=commonLen M U
    let D:=commonD M U
    let rows:=rowsI M B d
    MWell W B d (expandM M ν W s p)∧∃ Z V : M.Str,PopulatedTableI M W B D L d (expandM M ν W s p) Z∧
      M.length V=suc M (MMarkerAddr M rows L)∧
      (∀ j,strict M j (M.length V)→(M.bit j V↔MEmitBit M D rows L j Z)) := by
  dsimp only
  let ν : NEnv M:=fun i=>if i=0 then q else if i=1 then w else if i=2 then m else t
  let d:=formulaDepth p
  let B:=mpow M S (fanDegree p)
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  let n : NEnv M:=fun i=>if i=0 then q else if i=1 then w else if i=2 then m else if i=3 then t else
    if i=4 then W else if i=5 then B else if i=6 then L else D
  have hν : ∀ i,M.le (ν i) S := by
    intro i;unfold ν;split <;> first | assumption | split <;> first | assumption | split <;> assumption
  have hwell:=expandM_wellI F H s S W ν hS hW hν hs p
  have he : (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3))=ν := by
    funext i
    by_cases h : i=0
    · simp [ν,n,h]
    · by_cases h1 : i=1
      · simp [ν,n,h,h1]
      · by_cases h2 : i=2 <;> simp [ν,n,h,h1,h2]
  have hwell' : MWell (n 4) (n 5) d (expandM M (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) (n 4) s p) := by
    rw [he];exact hwell
  obtain ⟨Z,hZ⟩:=tableModel_existsI F H s d p hp n
  rw [he] at hZ
  have hz : PopulatedTableI M W B D L d (expandM M ν W s p) Z := hZ
  obtain ⟨V,hV,hbits⟩:=represented_raw_tokens M H D rows L Z
  exact ⟨hwell,Z,V,hz,hV,by rw [hV];exact hbits⟩

theorem native_prefix_raw_compilerI (k : PaperI.Native.Kind) (S W q w m t : M.Num)
    (hS : M.le (nv M 2) S) (hW : M.le W S) (hq : M.le q S) (hw : M.le w S)
    (hm : M.le m S) (ht : M.le t S) (hs : ∀ j,M.le (M.length (s j)) S) :
    let ν : NEnv M:=fun i=>if i=0 then q else if i=1 then w else if i=2 then m else t
    let p:=PaperI.RankFormula.validNativeTraceFormula k
    let d:=formulaDepth p
    let B:=mpow M S (fanDegree p)
    let U:=commonU M W B d
    let L:=commonLen M U
    let D:=commonD M U
    let rows:=rowsI M B d
    ∃ Z V : M.Str,PopulatedTableI M W B D L d (expandM M ν W s p) Z∧
      M.length V=suc M (MMarkerAddr M rows L)∧
      (∀ j,strict M j (M.length V)→(M.bit j V↔MEmitBit M D rows L j Z))∧
      ((∃ A : M.Str,Eval M ν (rawInputs M V A) actualRawVerifierFormula)↔
       (∃ T : M.Str,M.length T=W∧Eval M ν (replaceTrace M s T) p)) := by
  dsimp only
  let p:=PaperI.RankFormula.validNativeTraceFormula k
  let ν : NEnv M:=fun i=>if i=0 then q else if i=1 then w else if i=2 then m else t
  let d:=formulaDepth p
  let B:=mpow M S (fanDegree p)
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  obtain ⟨hwell,Z,V,hZ,hV,hbits⟩:=prefix_raw_compilerI F H s p (native_NoSE k) S W q w m t hS hW hq hw hm ht hs
  refine ⟨Z,V,hZ,hV,hbits,?_⟩
  exact fixed_native_raw_bridgeI F H s k ν W B Z V hwell hZ hV (by dsimp only;intro j hj;exact hbits j (hV.symm ▸ hj))

/-- Model omission transfers to the literal raw SAT statement on the
represented fixed compiler output, rather than an abstract SAT predicate. -/
theorem native_trace_omission_rawI (k : PaperI.Native.Kind) (ν : NEnv M) (W B : M.Num)
    (Z V : M.Str)
    (hw : MWell W B (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k))
       (expandM M ν W s (PaperI.RankFormula.validNativeTraceFormula k)))
    (hz : let p:=PaperI.RankFormula.validNativeTraceFormula k; let d:=formulaDepth p
      PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W s p) Z)
    (hV : let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)
      M.length V=suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))
    (hbits : let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k); let U:=commonU M W B d
      ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M U)))→
       (M.bit j V↔MEmitBit M (commonD M U) (rowsI M B d) (commonLen M U) j Z))
    (homit : ¬∃ T : M.Str,M.length T=W∧Eval M ν (replaceTrace M s T) (PaperI.RankFormula.validNativeTraceFormula k)) :
    ¬∃ A : M.Str,Eval M ν (rawInputs M V A) actualRawVerifierFormula :=
  fun h=>homit ((fixed_native_raw_bridgeI F H s k ν W B Z V hw hz hV hbits).mp h)

end Windows

def termScopedB (num str : Nat) : NTerm→Bool
  | .var i=>decide (i<num)
  | .zero|.one=>true
  | .add a b|.mul a b=>termScopedB num str a && termScopedB num str b
  | .length i=>decide (i<str)
theorem termScopedB_exact (num str : Nat) (t : NTerm) :
    termScopedB num str t=true↔termScoped num str t := by
  induction t <;> simp_all [termScopedB,termScoped]

def formulaScopedB (num str : Nat) : Formula→Bool
  | .falsum|.truth=>true
  | .eq a b|.le a b=>termScopedB num str a && termScopedB num str b
  | .strEq i j=>decide (i<str) && decide (j<str)
  | .bit a j=>termScopedB num str a && decide (j<str)
  | .not p=>formulaScopedB num str p
  | .and p q|.or p q|.implies p q=>formulaScopedB num str p && formulaScopedB num str q
  | .allLE t p|.someLE t p=>termScopedB num str t && formulaScopedB (num+1) str p

theorem formulaScopedB_exact (num str : Nat) (p : Formula) :
    formulaScopedB num str p=true↔formulaScoped num str p := by
  induction p generalizing num <;> simp_all [formulaScopedB,formulaScoped,termScopedB_exact]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem actualRawVerifier_scoped : formulaScoped 0 2 actualRawVerifierFormula :=
  (formulaScopedB_exact 0 2 actualRawVerifierFormula).mp (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem actualRawVerifier_noSE : NoSE actualRawVerifierFormula=true := by decide

#print axioms rawLiteral_span_codeI
#print axioms clause_delimitersI
#print axioms window_length_uniqueI
#print axioms raw_window_canonicalI
#print axioms unitLocal_name_exactI
#print axioms physical_to_global_verifierI
#print axioms eval_appP
#print axioms eval_allP
#print axioms eval_impP
#print axioms eval_iffP
#print axioms rawToken_formula_semI
#print axioms rawTokenP_semI
#print axioms rawWindowP_semI
#print axioms rawLiteral_formula_semI
#print axioms rawLiteralP_semI
#print axioms rawWindow_boundsI
#print axioms rawWindow_uniqueI
#print axioms rawLiteral_boundsI
#print axioms partFormula_semI
#print axioms partP_semI
#print axioms clauseFormula_semI
#print axioms clauseP_semI
#print axioms clauseWindow_boundsI
#print axioms grammarFormula_semI
#print axioms grammarP_semI
#print axioms widthFormula_semI
#print axioms widthP_semI
#print axioms maxWitnessFormula_semI
#print axioms maxWitnessP_semI
#print axioms everyClauseSatFormula_semI
#print axioms everyClauseSatP_semI
#print axioms mval_lenI
#print axioms globalVerifierNFormula_semI
#print axioms actualRawVerifierFormula_semI
#print axioms globalVerifierN_uniqueI
#print axioms mterm_replace_traceI
#print axioms expandM_replace_traceI
#print axioms rawInputs0
#print axioms rawInputs1
#print axioms token_count_from_lengthI
#print axioms fixed_native_raw_bridgeI
#print axioms prefix_raw_compilerI
#print axioms native_prefix_raw_compilerI
#print axioms native_trace_omission_rawI
#print axioms termScopedB_exact
#print axioms formulaScopedB_exact
#print axioms actualRawVerifier_scoped
#print axioms actualRawVerifier_noSE
end PaperI.PrefixVerifier
