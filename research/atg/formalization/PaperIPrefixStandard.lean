import PaperIPrefixVerifier
import StandardV0
/-! Standard finite identification of the exact common-capacity raw compiler. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PaperI.PrefixStandard
open ATG.TwoSorted ATG.PaperII PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixBudget
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings
open PaperI.Native PaperI.TransitionProof
open scoped Classical

abbrev M := stdCanonical
abbrev H := std_satisfies_V0
abbrev F (s : SEnv M) := basic_facts M H s

theorem std_nvI (i : Nat) : (show Nat from nv M i)=i := by
  induction i with
  | zero=>rfl
  | succ i ih=>change (show Nat from nv M i)+1=i+1;rw [ih]

theorem std_mpowI (a : Nat) (d : Nat) : (show Nat from mpow M a d)=a^d := by
  induction d with
  | zero=>rfl
  | succ d ih=>change (show Nat from mpow M a d)*a=a^(d+1);rw [ih,Nat.pow_succ]

theorem std_spanI (B d : Nat) : (show Nat from mspan M B d)=span B d := by
  change (show Nat from mpow M (B+1) d)=span B d
  rw [std_mpowI]
  rfl

theorem std_strictI (a b : Nat) : strict M a b↔a<b := Nat.lt_iff_le_and_ne.symm

theorem std_termI (n : NEnv M) (s : SEnv M) (t : NTerm) :
    evalTerm M n s t=evalTerm listModel n (fun i=>(s i).val) t := by
  induction t <;> simp_all [evalTerm,listModel,stdCanonical]

theorem std_evalI (n : NEnv M) (s : SEnv M) (p : Formula) :
    Eval M n s p↔Eval listModel n (fun i=>(s i).val) p := by
  induction p generalizing n with
  | falsum|truth=>rfl
  | eq a b|le a b=>simp only [Eval,std_termI] <;> rfl
  | strEq i j=>simp only [Eval];exact ⟨fun h=>congrArg Subtype.val h,Subtype.ext⟩
  | bit t i=>simp only [Eval,std_termI];simp [stdCanonical,listModel,rawBit,List.getD_eq_getElem?_getD]
  | not p ih=>simp only [Eval,ih]
  | and p q ih ih'|or p q ih ih'|implies p q ih ih'=>simp only [Eval,ih,ih']
  | allLE t p ih|someLE t p ih=>simp only [Eval,std_termI,ih];rfl

def stdStrings (X Y : M.Str) : SEnv M :=
  fun i=>if i=0 then X else if i=1 then ⟨[],Or.inl rfl⟩ else Y

theorem stdStrings_exact (X Y : M.Str) :
    (fun i=>(stdStrings X Y i).val)=traceStrings X.val [] Y.val := by
  funext i
  unfold stdStrings traceStrings
  split <;> try rfl
  split <;> rfl

theorem std_rowField_equivI (X Y : M.Str) (p : Formula) (hp : NoSE p=true)
    (ν : NEnv M) (W B D L row f v : Nat) (d : Nat) :
    RowFieldI M W B D L row f v d (expandM M ν W (stdStrings X Y) p)↔
      RowField W B d D L row f v (expand X.val Y.val W ν p) := by
  let n : NEnv M:=fun i=>if i=0 then W else if i=1 then B else if i=2 then D else if i=3 then L else if i=4 then row else if i=5 then f else if i=6 then v else ν (i-7)
  let η : Nat→E:=fun i=>free (i+7)
  have ht : (fun i=>V M n (stdStrings X Y) 0 (η i))=ν := by
    funext i;unfold η;rw [val_free];unfold n;simp
  have ht' : (fun i=>V listModel n (traceStrings X.val [] Y.val) 0 (η i))=ν := by
    funext i;unfold η;rw [val_free];unfold n;simp
  have hm:=rowField_semI M H d 0 p hp η (free 0) (free 1) (free 3) (free 2) (free 4) (free 5) (free 6) n (stdStrings X Y)
    (fun i=>stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _)
  have hf:=rowField_sem d 0 p hp η (free 0) (free 1) (free 3) (free 2) (free 4) (free 5) (free 6) n X.val Y.val
    (fun i=>stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _)
  rw [ht] at hm
  dsimp only at hf
  rw [ht'] at hf
  have he:=std_evalI n (stdStrings X Y) (rowFieldRel d p η (free 0) (free 1) (free 3) (free 2) (free 4) (free 5) (free 6) 0)
  rw [stdStrings_exact] at he
  exact hm.symm.trans (he.trans hf)

def recNumeric (r : Record) : Nat→Nat
  | 0=>r.headName | 1=>natV r.headPositive | 2=>r.tailStart | 3=>r.tailStep
  | 4=>r.tailCount | 5=>natV r.tailPositive | _=>0

theorem recRaw_coreI (L f v : Nat) (r : Record) (hf : f<6) (h : RecRaw L f v r) :
    v=recNumeric r f := by
  obtain ⟨u,hu,he,a,ha,b,hb,hL,hf'⟩:=h
  have hc : f=0∨f=1∨f=2∨f=3∨f=4∨f=5 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simpa [recNumeric] using hf'

theorem std_selected_row_commonI (X Y : M.Str) (p : Formula) (hp : NoSE p=true)
    (ν : NEnv M) (W B row : Nat) (d : Nat)
    (hwM : MWell W B d (expandM M ν W (stdStrings X Y) p))
    (hw : Well W B d (expand X.val Y.val W ν p))
    (hr : row<rows B d) :
    let U:=(show Nat from commonU M W B d)
    let L:=(show Nat from commonLen M U)
    let D:=(show Nat from commonD M U)
    let r:=selectedRow W B d D row (expand X.val Y.val W ν p)
    (clauseTokens r.clause).length+6≤L := by
  dsimp only
  let s:=stdStrings X Y
  let U:=(show Nat from commonU M W B d)
  let L:=(show Nat from commonLen M U)
  let D:=(show Nat from commonD M U)
  let r:=selectedRow W B d D row (expand X.val Y.val W ν p)
  have hrM : strict M row (rowsI M B d) := by
    rw [std_strictI]
    change row<(show Nat from mspan M B d)*(B+(show Nat from nv M 2))+(show Nat from nv M 2)
    rw [std_spanI,std_nvI]
    exact hr
  obtain ⟨mr,hchoice,hsmall,u,a,b,ha,hcap,hfield⟩:=rowRecord_commonI (F s) H s W B row d (expandM M ν W s p) hwM hrM
  have hcore : ∀ f,f<6→(show Nat from fieldPick f mr.hn mr.hp mr.x mr.step mr.count mr.pol a b)=recNumeric r f := by
    intro f hf
    let v:=(show Nat from fieldPick f mr.hn mr.hp mr.x mr.step mr.count mr.pol a b)
    have hM:RowFieldI M W B D L row (nv M f) v d (expandM M ν W s p) := (hfield f v (by omega)).mpr rfl
    have hM' : RowFieldI M W B D L row f v d (expandM M ν W s p) := by have he:=std_nvI f;rw [←he];exact hM
    have hS:RowField W B d D L row f v (expand X.val Y.val W ν p) := (std_rowField_equivI X Y p hp ν W B D L row f v d).mp hM'
    exact recRaw_coreI L f v r hf ((rowField_selected W B d D L row f v (expand X.val Y.val W ν p) hw hr).mp hS)
  have hn : (show Nat from mr.hn)=r.headName:=hcore 0 (by decide)
  have hx : (show Nat from mr.x)=r.tailStart:=hcore 2 (by decide)
  have ht : (show Nat from mr.step)=r.tailStep:=hcore 3 (by decide)
  have hc : (show Nat from mr.count)=r.tailCount:=hcore 4 (by decide)
  have hbound:=common_len_boundI (F s) H s U mr hsmall
  change 5+(show Nat from mr.hn)+((show Nat from mr.count)*((show Nat from mr.x)+3)+(show Nat from mr.step)*((show Nat from mr.count)*(show Nat from mr.count)))+6≤L at hbound
  rw [hn,hx,ht,hc] at hbound
  have htri := tri_double r.tailCount
  have htri' : tri r.tailCount≤r.tailCount*r.tailCount:=by omega
  have hpre : tailPrefix r.tailStart r.tailStep r.tailCount≤r.tailCount*(r.tailStart+3)+r.tailStep*(r.tailCount*r.tailCount) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ htri') _
  change (clauseTokens r.clause).length+6≤L
  rw [record_tokens_length]
  omega

theorem std_rowsI (B d : Nat) : (show Nat from rowsI M B d)=rows B d := by
  change (show Nat from mspan M B d)*(B+(show Nat from nv M 2))+(show Nat from nv M 2)=rows B d
  rw [std_spanI,std_nvI];rfl

theorem std_tableCoord_equivI (X Y : M.Str) (p : Formula) (hp : NoSE p=true)
    (ν : NEnv M) (W B D L j : Nat) (d : Nat) :
    TableCoordinateI M W B D L j d (expandM M ν W (stdStrings X Y) p)↔
      TableCoordinate W B d D L j (expand X.val Y.val W ν p) := by
  unfold TableCoordinateI TableCoordinate
  change (j=(show Nat from rowsI M B d)*(show Nat from nv M 8)*(D+1) ∨
    ∃ row : Nat,strict M row (rowsI M B d)∧∃ f : Nat,f≤(show Nat from nv M 7)∧∃ v : Nat,v≤D∧
      j=(row*(show Nat from nv M 8)+f)*(D+1)+v∧RowFieldI M W B D L row f v d (expandM M ν W (stdStrings X Y) p))↔_
  simp only [std_rowsI,std_nvI,std_strictI,tableAddr,std_rowField_equivI X Y p hp ν W B D L]

theorem std_mark_canon (X : Word) : Canon (mark X) := by
  apply Or.inr
  simp [mark]

theorem std_tableWire_canon (D : Nat) (ds : List Descriptor) : Canon (tableWire D ds) :=
  std_mark_canon _

theorem std_encodeCNF_canon (f : CNF) : Canon (encodeCNF f) := by
  apply Or.inr
  simp [encodeCNF]

theorem std_table_exactI (X Y : M.Str) (p : Formula) (hp : NoSE p=true)
    (ν : NEnv M) (W B : Nat) (d : Nat) (Z : M.Str)
    (hwM : MWell W B d (expandM M ν W (stdStrings X Y) p))
    (hw : Well W B d (expand X.val Y.val W ν p))
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W (stdStrings X Y) p) Z) :
    let U:=(show Nat from commonU M W B d)
    let L:=(show Nat from commonLen M U)
    let D:=(show Nat from commonD M U)
    let ds:=selectedTable W B d D L (expand X.val Y.val W ν p)
    Z.val=tableWire D ds∧(∀ desc∈ds,descriptorGood D L desc) := by
  dsimp only
  let s:=stdStrings X Y
  let U:=(show Nat from commonU M W B d)
  let L:=(show Nat from commonLen M U)
  let D:=(show Nat from commonD M U)
  let e:=expand X.val Y.val W ν p
  let ds:=selectedTable W B d D L e
  have hL : ∀ row<rows B d,(clauseTokens (selectedRow W B d D row e).clause).length+6≤L :=
    fun row hr=>std_selected_row_commonI X Y p hp ν W B row d hwM hw hr
  have hlen : Z.val.length=rows B d*8*(D+1)+1 := by
    have hh:=hz.1
    change Z.val.length=(show Nat from rowsI M B d)*(show Nat from nv M 8)*(D+1)+1 at hh
    rwa [std_rowsI,std_nvI] at hh
  have hlen' : (tableWire D ds).length=rows B d*8*(D+1)+1 := by rw [tableWire_length,selectedTable_length]
  refine ⟨?_,?_⟩
  · apply canon_ext Z.property (std_tableWire_canon D ds)
    intro j
    by_cases hj : j<Z.val.length
    · have hjM : strict M j (M.length Z) := (std_strictI _ _).mpr hj
      have heq: (rawBit j Z.val↔TableCoordinate W B d D L j e) :=
        (hz.2 j hjM).trans (std_tableCoord_equivI X Y p hp ν W B D L j d)
      exact heq.trans ((tableCoordinate_exact W B d D L j e hw hL).trans (by
        simp [bitAt,rawBit,List.getD_eq_getElem?_getD,ds]))
    · have hj' : ¬j<(tableWire D ds).length := by rwa [hlen',←hlen]
      exact ⟨fun h=>False.elim (hj (rawBit_lt h)),
        fun h=>False.elim (hj' (rawBit_lt h))⟩
  · intro desc hdesc
    have hx:=List.mem_iff_getElem.mp hdesc
    obtain ⟨row,hr',he⟩:=hx
    have hr : row<rows B d := by rwa [←selectedTable_length W B d D L e]
    have hd : desc=paddedDescriptor L (selectedRow W B d D row e) := by
      rw [←he]
      exact (selectedTable_get W B d D L e row hr).symm ▸ (by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr',Option.getD_some])
    rw [hd]
    refine ⟨?_,padded_desc_length L _ (hL row hr)⟩
    intro f hf
    have hrM : strict M row (rowsI M B d) := by rw [std_strictI];change row<(show Nat from rowsI M B d);rw [std_rowsI];exact hr
    obtain ⟨mr,hchoice,hsmall,u,a,b,ha,hcap,hfield⟩:=rowRecord_commonI (F s) H s W B row d (expandM M ν W s p) hwM hrM
    let v:=(show Nat from fieldPick f mr.hn mr.hp mr.x mr.step mr.count mr.pol a b)
    have hv : RowFieldI M W B D L row (nv M f) v d (expandM M ν W s p) := (hfield f v hf).mpr rfl
    have hv' : RowFieldI M W B D L row f v d (expandM M ν W s p) := by have he:=std_nvI f;rw [←he];exact hv
    have hStd := (std_rowField_equivI X Y p hp ν W B D L row f v d).mp hv'
    have hvEq := (recRaw_exact L f v (selectedRow W B d D row e) hf (hL row hr)).mp
      ((rowField_selected W B d D L row f v e hw hr).mp hStd)
    rw [←hvEq]
    exact hcap f hf

theorem std_emitted_word_exactI (X Y : M.Str) (p : Formula) (hp : NoSE p=true)
    (ν : NEnv M) (W B : Nat) (d : Nat) (Z V : M.Str)
    (hwM : MWell W B d (expandM M ν W (stdStrings X Y) p))
    (hw : Well W B d (expand X.val Y.val W ν p))
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W (stdStrings X Y) p) Z)
    (hV : M.length V=suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))
    (hbits : ∀ j,strict M j (M.length V)→
      (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z)) :
    let U:=(show Nat from commonU M W B d)
    let L:=(show Nat from commonLen M U)
    let D:=(show Nat from commonD M U)
    let ds:=selectedTable W B d D L (expand X.val Y.val W ν p)
    V.val=encodeCNF (descriptorCNF ds) := by
  dsimp only
  let U:=(show Nat from commonU M W B d)
  let L:=(show Nat from commonLen M U)
  let D:=(show Nat from commonD M U)
  let ds:=selectedTable W B d D L (expand X.val Y.val W ν p)
  obtain ⟨he,hd⟩:=std_table_exactI X Y p hp ν W B d Z hwM hw hz
  have hlen : V.val.length=3*(11+rows B d*L)+1 := by
    change V.val.length=(show Nat from nv M 3)*((show Nat from nv M 11)+(show Nat from rowsI M B d)*L)+1 at hV
    rwa [std_nvI,std_nvI,std_rowsI] at hV
  have hlen' : (encodeCNF (descriptorCNF ds)).length=3*(11+rows B d*L)+1 := by
    rw [←render_cnf,←tableTokens_actual,List.length_append,render_length _ (table_token_range ds),tableTokens_length hd,selectedTable_length];rfl
  apply canon_ext V.property (std_encodeCNF_canon _)
  intro j
  by_cases hj : j<V.val.length
  · have hjM : strict M j (M.length V) := (std_strictI _ _).mpr hj
    let n : NEnv M:=emitEnv (rows B d) L D j
    have hh:=emit_native_semI M n (fun _=>Z)
    have hrows : (show Nat from rowsI M B d)=rows B d := std_rowsI B d
    have hh' : Eval M n (fun _=>Z) emitFormula↔MEmitBit M D (rowsI M B d) L j Z := by
      change rowsI M B d=(show M.Num from rows B d) at hrows
      rw [hrows]
      exact hh
    have heval := std_evalI n (fun _=>Z) emitFormula
    change Eval M n (fun _=>Z) emitFormula↔Eval listModel n (fun _=>Z.val) emitFormula at heval
    rw [he] at heval
    have hs := emit_formula_native_exact hd j
    rw [selectedTable_length] at hs
    exact (hbits j hjM).trans (hh'.symm.trans (heval.trans (hs.trans (by simp [bitAt,rawBit,List.getD_eq_getElem?_getD,ds]))))
  · have hj' : ¬j<(encodeCNF (descriptorCNF ds)).length := by rwa [hlen',←hlen]
    exact ⟨fun h=>False.elim (hj (rawBit_lt h)),
      fun h=>False.elim (hj' (rawBit_lt h))⟩

structure ModelRecMatches (mr : MRec M) (r : Record) : Prop where
  hn : (show Nat from mr.hn)=r.headName
  hp : (show Nat from mr.hp)=natV r.headPositive
  x : (show Nat from mr.x)=r.tailStart
  step : (show Nat from mr.step)=r.tailStep
  count : (show Nat from mr.count)=r.tailCount
  pol : (show Nat from mr.pol)=natV r.tailPositive

theorem std_selected_fieldsI (X Y : M.Str) (p : Formula) (hp : NoSE p=true)
    (ν : NEnv M) (W B D L row : Nat) (d : Nat)
    (hw : Well W B d (expand X.val Y.val W ν p)) (hr : row<rows B d)
    (mr : MRec M) (a b : M.Num)
    (hfield : ∀ f v,f<8→(RowFieldI M W B D L row (nv M f) v d (expandM M ν W (stdStrings X Y) p)↔
      v=fieldPick f mr.hn mr.hp mr.x mr.step mr.count mr.pol a b)) :
    ModelRecMatches mr (selectedRow W B d D row (expand X.val Y.val W ν p)) := by
  let r:=selectedRow W B d D row (expand X.val Y.val W ν p)
  have hcore : ∀ f,f<6→(show Nat from fieldPick f mr.hn mr.hp mr.x mr.step mr.count mr.pol a b)=recNumeric r f := by
    intro f hf
    let v:=(show Nat from fieldPick f mr.hn mr.hp mr.x mr.step mr.count mr.pol a b)
    have hM:RowFieldI M W B D L row (nv M f) v d (expandM M ν W (stdStrings X Y) p) := (hfield f v (by omega)).mpr rfl
    have hM' : RowFieldI M W B D L row f v d (expandM M ν W (stdStrings X Y) p) := by have he:=std_nvI f;rw [←he];exact hM
    have hS:RowField W B d D L row f v (expand X.val Y.val W ν p) := (std_rowField_equivI X Y p hp ν W B D L row f v d).mp hM'
    exact recRaw_coreI L f v r hf ((rowField_selected W B d D L row f v (expand X.val Y.val W ν p) hw hr).mp hS)
  exact ⟨hcore 0 (by decide),hcore 1 (by decide),hcore 2 (by decide),hcore 3 (by decide),hcore 4 (by decide),hcore 5 (by decide)⟩

theorem std_record_clause_satI (A : Word) (mr : MRec M) (r : Record) (hm : ModelRecMatches mr r) :
    MRecSat M (fun i=>rawBit i A) mr↔ClauseSat (wordVal A) r.clause := by
  have hbool (i : Nat) (b : Bool) : ((rawBit i A↔natV b=1)↔wordVal A i=b) := by
    cases b <;> simp [rawBit,wordVal,natV,List.getD_eq_getElem?_getD]
  unfold MRecSat
  simp only [std_strictI]
  change ((rawBit mr.hn A↔(show Nat from mr.hp)=1)∨∃ i : Nat,i<mr.count∧(rawBit ((show Nat from mr.x)+i*(show Nat from mr.step)) A↔(show Nat from mr.pol)=1))↔_
  change ((rawBit (show Nat from mr.hn) A↔(show Nat from mr.hp)=1)∨∃ i : Nat,i<(show Nat from mr.count)∧(rawBit ((show Nat from mr.x)+i*(show Nat from mr.step)) A↔(show Nat from mr.pol)=1))↔_
  rw [hm.hn,hm.hp,hm.x,hm.step,hm.count,hm.pol,hbool]
  rw [Record.clause,clause_cons]
  simp only [LTrue,ClauseSat,List.mem_map,List.mem_range]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨r.tailStart+i*r.tailStep,r.tailPositive⟩,⟨i,hi,rfl⟩,(hbool _ _).mp h⟩
  · rintro ⟨l,⟨i,hi,rfl⟩,h⟩
    exact ⟨i,hi,(hbool _ _).mpr h⟩

theorem std_physical_rows_satI (X Y : M.Str) (p : Formula) (hp : NoSE p=true)
    (ν : NEnv M) (W B : Nat) (d : Nat) (Z V A : M.Str)
    (hwM : MWell W B d (expandM M ν W (stdStrings X Y) p))
    (hw : Well W B d (expand X.val Y.val W ν p))
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W (stdStrings X Y) p) Z)
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
       (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z))
    (h0 : ¬M.bit M.zero A) (h1 : ¬M.bit M.one A) :
    let U:=(show Nat from commonU M W B d)
    let L:=(show Nat from commonLen M U)
    let D:=(show Nat from commonD M U)
    ∀ row<rows B d,RawHitI M (PhysicalRowCode M V L row) (fun i=>M.bit i A)↔
      ClauseSat (wordVal A.val) (selectedRow W B d D row (expand X.val Y.val W ν p)).clause := by
  dsimp only
  let s:=stdStrings X Y
  let U:=(show Nat from commonU M W B d)
  let L:=(show Nat from commonLen M U)
  let D:=(show Nat from commonD M U)
  let e:=expandM M ν W s p
  intro row hr
  have hrM : strict M row (rowsI M B d) := by rw [std_strictI];change row<(show Nat from rowsI M B d);rw [std_rowsI];exact hr
  obtain ⟨mr,hr1,hs,u,a,b,ha,hcap,hfield⟩:=rowRecord_commonI (F s) H s W B row d e hwM hrM
  have hrow:=rowToken_populatedI (F s) H s W B D L row d e Z hz hrM mr a b hcap hfield
  have hRows:=all_rows_populatedI (F s) H s W B d e Z hwM hz
  have hSat:=physical_raw_clause_satI (F s) H s D (rowsI M B d) L row Z V A mr u a b
    (commonLen_posI (F s) H s U) hRows hbits hrM ha hs.hp hs.pol hrow h0 h1
  exact hSat.trans (std_record_clause_satI A.val mr _ (std_selected_fieldsI X Y p hp ν W B D L row d hw hr mr a b hfield))

theorem std_selected_row_namesI (X Y : M.Str) (p : Formula) (hp : NoSE p=true)
    (ν : NEnv M) (W B : Nat) (d : Nat)
    (hwM : MWell W B d (expandM M ν W (stdStrings X Y) p))
    (hw : Well W B d (expand X.val Y.val W ν p)) :
    let U:=(show Nat from commonU M W B d)
    let D:=(show Nat from commonD M U)
    ∀ row<rows B d,∀ l∈(selectedRow W B d D row (expand X.val Y.val W ν p)).clause,
      l.zeroBasedName≤W+span B d+1 := by
  dsimp only
  let s:=stdStrings X Y
  let U:=(show Nat from commonU M W B d)
  let L:=(show Nat from commonLen M U)
  let D:=(show Nat from commonD M U)
  let e:=expandM M ν W s p
  intro row hr l hl
  let r:=selectedRow W B d D row (expand X.val Y.val W ν p)
  have hrM : strict M row (rowsI M B d) := by rw [std_strictI];change row<(show Nat from rowsI M B d);rw [std_rowsI];exact hr
  obtain ⟨mr,hchoice,hs,u,a,b,ha,hcap,hfield⟩:=rowRecord_commonI (F s) H s W B row d e hwM hrM
  have hmatch:=std_selected_fieldsI X Y p hp ν W B D L row d hw hr mr a b hfield
  have hnames:=row_name_capI (F s) H s W B D row d e mr hwM hchoice
  change l∈r.clause at hl
  rw [Record.clause,List.mem_cons,List.mem_map] at hl
  rcases hl with rfl|⟨i,hi,rfl⟩
  · have h:=hnames.1
    change (show Nat from mr.hn)≤W+(show Nat from mspan M B d)+1 at h
    rwa [hmatch.hn,std_spanI] at h
  · have hi':i<r.tailCount := List.mem_range.mp hi
    have hiM:strict M i mr.count := by rw [std_strictI];change i<(show Nat from mr.count);rwa [hmatch.count]
    have h:=hnames.2 i hiM
    change (show Nat from mr.x)+i*(show Nat from mr.step)≤W+(show Nat from mspan M B d)+1 at h
    rwa [hmatch.x,hmatch.step,std_spanI] at h

theorem std_descriptor_widthI (X Y : M.Str) (p : Formula) (hp : NoSE p=true)
    (ν : NEnv M) (W B : Nat) (d : Nat)
    (hwM : MWell W B d (expandM M ν W (stdStrings X Y) p))
    (hw : Well W B d (expand X.val Y.val W ν p)) :
    let U:=(show Nat from commonU M W B d)
    let L:=(show Nat from commonLen M U)
    let D:=(show Nat from commonD M U)
    formulaWidth (descriptorCNF (selectedTable W B d D L (expand X.val Y.val W ν p)))=W+span B d+2 := by
  dsimp only
  let e:=expand X.val Y.val W ν p
  let U:=(show Nat from commonU M W B d)
  let L:=(show Nat from commonLen M U)
  let D:=(show Nat from commonD M U)
  let ds:=selectedTable W B d D L e
  let cnf:=descriptorCNF ds
  have hnames:=std_selected_row_namesI X Y p hp ν W B d hwM hw
  apply Nat.le_antisymm
  · apply Selector.width_le
    intro c hc l hl
    rw [descriptorCNF,List.mem_append] at hc
    rcases hc with hc|hc
    · simp [falseUnits] at hc
      rcases hc with rfl|rfl <;> simp [neg] at hl <;> subst l <;> simp [neg]
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hq
      rw [padClause,List.mem_append,List.mem_append] at hl
      rcases hl with (hl|hl)|hl
      · have h:=hnames i.val i.isLt l hl
        omega
      · have he:=List.eq_of_mem_replicate hl
        subst l;simp [pos]
      · have he:=List.eq_of_mem_replicate hl
        subst l;simp [pos]
  · let row:=span B d*(B+2)+1
    have hr : row<rows B d := by unfold rows row;omega
    let desc:=paddedDescriptor L (selectedRow W B d D row e)
    have hdesc : desc∈ds := List.mem_ofFn.mpr ⟨⟨row,hr⟩,rfl⟩
    have hc : padClause desc.record.clause desc.pad3 desc.pad4 ∈ cnf :=
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨desc,hdesc,rfl⟩))
    have hl : pos (W+span B d+1)∈padClause desc.record.clause desc.pad3 desc.pad4 := by
      apply List.mem_append.mpr
      apply Or.inl
      apply List.mem_append.mpr
      apply Or.inl
      change pos (W+span B d+1)∈(selectedRow W B d D row e).clause
      rw [selectedRow_last]
      simp [pairRecord,Record.clause,pos]
    have h:=Selector.literal_lt_width hc hl
    change W+span B d+1<formulaWidth cnf at h
    exact h

/-- The whole raw checker has the exact dense width on the represented
compiler output, not a permissive padded assignment length. -/
theorem std_global_assignment_widthI (X Y : M.Str) (p : Formula)
    (ν : NEnv M) (W B : Nat) (d : Nat) (Z V A : M.Str)
    (hwM : MWell W B d (expandM M ν W (stdStrings X Y) p))
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W (stdStrings X Y) p) Z)
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
       (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z))
    (h : GlobalRawVerifier M V A (MTokenCount M (rowsI M B d) (commonLen M (commonU M W B d)))) :
    A.val.length=W+span B d+3 := by
  let s:=stdStrings X Y
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rowsM:=rowsI M B d
  let e:=expandM M ν W s p
  let R:=GlobalRawCode M V (MTokenCount M rowsM L)
  let top:=suc M (M.add W (mspan M B d))
  obtain ⟨cap,hA,hmark,hwidth,⟨start,len,i,pol,hc,hl⟩,hsat⟩:=h.2.2.2
  have hrows:=all_rows_populatedI (F s) H s W B d e Z hwM hz
  have hgram:=physical_rows_grammarI (F s) H s W B d e Z V hwM hz hbits
  obtain ⟨hmax,⟨i',hmaxlit⟩⟩:=physical_rows_exact_widthI (F s) H s W B d e Z V hwM hz hbits
  have hle : M.le cap top := by
    rcases raw_window_canonicalI (F s) H s W B d e Z V hwM hz hbits start len hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨row,hr,rfl,rfl⟩
    · have he:=unit_window_localI (F s) H s D rowsM L Z V 0 (by decide) hrows hbits
      have hh:=unitLocal_name_exactI (F s) H s (nv M 0) i cap pol (rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mp h) hl)
      rw [hh.1];exact (F s).B9 _
    · have he:=unit_window_localI (F s) H s D rowsM L Z V 1 (by decide) hrows hbits
      have hh:=unitLocal_name_exactI (F s) H s (nv M 1) i cap pol (rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mp h) hl)
      rw [hh.1,nv_one (F s) H s]
      exact one_le_of_posI (F s) H s _ ((F s).B11 _ _ |>.mp ((F s).B9 _))
    · have he:=row_window_exactI (F s) H s rowsM L row V hr
      exact hmax row hr i cap pol (rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mp h) hl)
  have hge : M.le top cap := by
    let row:=suc M (realRowsI M B d)
    have hr:=final_row_insideI (F s) H s B d
    have he:=row_window_exactI (F s) H s rowsM L row V hr
    have hg:=clause_grammar_congrI (F s) H s L _ _ (fun j c=>(he j c).symm) (hgram row hr)
    exact hwidth _ _ hg i' top M.one (rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mpr h) hmaxlit)
  have heq:= (F s).B7 _ _ hle hge
  rw [heq] at hA
  change A.val.length=W+(show Nat from mspan M B d)+1+1+1 at hA
  rw [std_spanI] at hA
  omega

theorem std_global_verifier_cnfI (X Y : M.Str) (p : Formula) (hp : NoSE p=true)
    (ν : NEnv M) (W B : Nat) (d : Nat) (Z V A : M.Str)
    (hwM : MWell W B d (expandM M ν W (stdStrings X Y) p))
    (hw : Well W B d (expand X.val Y.val W ν p))
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W (stdStrings X Y) p) Z)
    (hV : M.length V=suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
       (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z)) :
    let U:=(show Nat from commonU M W B d)
    let L:=(show Nat from commonLen M U)
    let D:=(show Nat from commonD M U)
    let ds:=selectedTable W B d D L (expand X.val Y.val W ν p)
    GlobalRawVerifier M V A (MTokenCount M (rowsI M B d) L)↔
      A.val.length=W+span B d+3∧CNFSat (wordVal A.val) (descriptorCNF ds) := by
  dsimp only
  let s:=stdStrings X Y
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let e:=expandM M ν W s p
  let e':=expand X.val Y.val W ν p
  have hbool : ∀ i : Nat, (¬M.bit i A)↔wordVal A.val i=false := by
    intro i
    change (¬rawBit i A.val)↔_
    simp [rawBit,wordVal,List.getD_eq_getElem?_getD]
  rw [selectedCNF_sat]
  constructor
  · intro h
    have hlen:=std_global_assignment_widthI X Y p ν W B d Z V A hwM hz hbits h
    obtain ⟨h0,h1,hrows⟩:=global_verifier_to_physicalI (F s) H s W B d e Z V A hwM hz hbits h
    refine ⟨hlen,(hbool 0).mp h0,(hbool 1).mp h1,?_⟩
    intro row hr
    have hrM : strict M row (rowsI M B d) := by rw [std_strictI];change row<(show Nat from rowsI M B d);rw [std_rowsI];exact hr
    exact (std_physical_rows_satI X Y p hp ν W B d Z V A hwM hw hz hbits h0 h1 row hr).mp (hrows row hrM)
  · rintro ⟨hlen,h0,h1,hrows⟩
    have h0':¬M.bit M.zero A := (hbool 0).mpr h0
    have h1':¬M.bit M.one A := (hbool 1).mpr h1
    have hA : M.length A=suc M (M.add (M.add W (mspan M B d)) (nv M 2)) := by
      change A.val.length=W+(show Nat from mspan M B d)+(show Nat from nv M 2)+1
      rw [std_spanI,std_nvI]
      omega
    apply physical_to_global_verifierI (F s) H s W B d e Z V A hwM hz hV hbits hA h0' h1'
    intro row hr
    have hr' : (show Nat from row)<rows B d := by
      have hh: (show Nat from row)<(show Nat from rowsI M B d):=(std_strictI _ _).mp hr
      rwa [std_rowsI] at hh
    exact (std_physical_rows_satI X Y p hp ν W B d Z V A hwM hw hz hbits h0' h1' row hr').mpr (hrows row hr')

theorem wordVal_mark_cnfI (f : CNF) (a : Word) (hlen : a.length=formulaWidth f) :
    CNFSat (wordVal (mark a)) f↔CNFSat (wordVal a) f := by
  have hbit : ∀ c∈f,∀ l∈c,wordVal (mark a) l.zeroBasedName=wordVal a l.zeroBasedName := by
    intro c hc l hl
    have hi:=Selector.literal_lt_width hc hl
    rw [←hlen] at hi
    unfold wordVal
    exact mark_getD_data hi
  constructor <;> intro h c hc
  all_goals obtain ⟨l,hl,hh⟩:=h c hc
  · exact ⟨l,hl,by unfold LTrue at *;rw [←hbit c hc l hl];exact hh⟩
  · exact ⟨l,hl,by unfold LTrue at *;rw [hbit c hc l hl];exact hh⟩

theorem std_actualRawParser_agreementI (X Y : M.Str) (p : Formula) (hp : NoSE p=true)
    (ν : NEnv M) (W B : Nat) (d : Nat) (Z V : M.Str) (a : Word)
    (hwM : MWell W B d (expandM M ν W (stdStrings X Y) p))
    (hw : Well W B d (expand X.val Y.val W ν p))
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d (expandM M ν W (stdStrings X Y) p) Z)
    (hV : M.length V=suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))
    (hbits : ∀ j,strict M j (M.length V)→
      (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z)) :
    Eval M ν (rawInputs M V ⟨mark a,std_mark_canon a⟩) actualRawVerifierFormula↔
      RawParser.verify V.val (mark a)=true := by
  let s:=stdStrings X Y
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let ds:=selectedTable W B d D L (expand X.val Y.val W ν p)
  let cnf:=descriptorCNF ds
  let A : M.Str:=⟨mark a,std_mark_canon a⟩
  let Nn:=MTokenCount M (rowsI M B d) L
  have heq:=std_emitted_word_exactI X Y p hp ν W B d Z V hwM hw hz hV hbits
  have hbits':∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) L))→
      (M.bit j V↔MEmitBit M D (rowsI M B d) L j Z) := by rw [←hV];exact hbits
  have hwidth:=std_descriptor_widthI X Y p hp ν W B d hwM hw
  change formulaWidth cnf=W+span B d+2 at hwidth
  have hparser : RawParser.verify V.val (mark a)=true↔a.length=formulaWidth cnf∧CNFSat (wordVal a) cnf := by
    rw [heq,RawParser.verify,RawParser.parse_complete,show RawParser.stripMarker (mark a)=some a from (RawParser.stripMarker_iff _ _).mpr rfl]
    exact verifier_cnf_exact cnf a
  have hglobal := std_global_verifier_cnfI X Y p hp ν W B d Z V A hwM hw hz hV hbits'
  have hsem := actualRawVerifierFormula_semI (F (rawInputs M V A)) H (rawInputs M V A) ν
  change (Eval M ν (rawInputs M V A) actualRawVerifierFormula↔∃ N,GlobalRawVerifier M V A N) at hsem
  rw [hsem,hparser]
  constructor
  · rintro ⟨N',h⟩
    have he:=token_count_from_lengthI (F s) H s V Nn N' hV h.1
    subst N'
    obtain ⟨ha,hs⟩:=hglobal.mp h
    have hlen : a.length=formulaWidth cnf := by
      change (mark a).length=W+span B d+3 at ha
      rw [mark,List.length_append] at ha
      simp only [List.length_cons,List.length_nil] at ha
      omega
    exact ⟨hlen,(wordVal_mark_cnfI cnf a hlen).mp hs⟩
  · rintro ⟨hlen,hs⟩
    refine ⟨Nn,hglobal.mpr ⟨?_,(wordVal_mark_cnfI cnf a hlen).mpr hs⟩⟩
    change (mark a).length=W+span B d+3
    rw [mark,List.length_append,hlen,hwidth]
    rfl

theorem std_assignment_markI (A : M.Str) (h : A.val≠[]) :
    ∃ a : Word,A=⟨mark a,std_mark_canon a⟩ := by
  rcases A.property with he|he
  · exact False.elim (h he)
  · obtain ⟨a,ha⟩:=List.getLast?_eq_some_iff.mp he
    exact ⟨a,Subtype.ext ha⟩

theorem std_replaceTrace_exactI (X Y T : M.Str) :
    (fun i=>(replaceTrace M (stdStrings X Y) T i).val)=traceStrings X.val T.val Y.val := by
  funext i
  unfold replaceTrace stdStrings traceStrings
  by_cases h : i=0
  · simp [h]
  · by_cases h' : i=1 <;> simp [h,h']

/-- Original executable finite SAT parser versus original supplied native
trace checker, using the exact internally emitted common-capacity word. -/
theorem std_native_emitter_parser_traceI (k : Kind) (C : Code) (X : M.Str) (input : Word) (t B : Nat)
    (Z V : M.Str) (hp : parseMarked k X.val=some C)
    (hB : fanout (prefixExpr k C.q X.val input t)≤B)
    (hwM : let Y : M.Str:=⟨mark input,std_mark_canon input⟩
       let ν : NEnv M:=PaperI.RankFormula.dynamicEnv C.q (width C.q) input.length t
       let W:=nativePrefixSize k C.q input.length t
       let p:=PaperI.RankFormula.validNativeTraceFormula k
       MWell W B (formulaDepth p) (expandM M ν W (stdStrings X Y) p))
    (hz : let Y : M.Str:=⟨mark input,std_mark_canon input⟩
       let ν : NEnv M:=PaperI.RankFormula.dynamicEnv C.q (width C.q) input.length t
       let W:=nativePrefixSize k C.q input.length t
       let p:=PaperI.RankFormula.validNativeTraceFormula k
       let d:=formulaDepth p
       PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d
        (expandM M ν W (stdStrings X Y) p) Z)
    (hV : let W:=nativePrefixSize k C.q input.length t; let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)
      M.length V=suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))
    (hbits : let W:=nativePrefixSize k C.q input.length t; let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k); let U:=commonU M W B d
      ∀ j,strict M j (M.length V)→
        (M.bit j V↔MEmitBit M (commonD M U) (rowsI M B d) (commonLen M U) j Z)) :
    (∃ a : Word,RawParser.verify V.val (mark a)=true)↔
      ∃ T : Word,checkPackedTrace k X.val (mark input) t T=true := by
  let Y : M.Str:=⟨mark input,std_mark_canon input⟩
  let ν : NEnv M:=PaperI.RankFormula.dynamicEnv C.q (width C.q) input.length t
  let W:=nativePrefixSize k C.q input.length t
  let p:=PaperI.RankFormula.validNativeTraceFormula k
  let d:=formulaDepth p
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let s:=stdStrings X Y
  have hwell : Well W B d (expand X.val Y.val W ν p) :=
    well_dimensions W B d _ (expand_atoms _ _ _ _ _) hB (depth_expand _ _ _ _ _)
  have hb' : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) L))→
       (M.bit j V↔MEmitBit M D (rowsI M B d) L j Z) := by
    intro j hj
    exact hbits j (hV.symm ▸ hj)
  have hbridge:=fixed_native_raw_bridgeI (F s) H s k ν W B Z V hwM hz hV hb'
  have hraw : (∃ a : Word,RawParser.verify V.val (mark a)=true)↔
      ∃ A : M.Str,Eval M ν (rawInputs M V A) actualRawVerifierFormula := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨⟨mark a,std_mark_canon a⟩,(std_actualRawParser_agreementI X Y p (native_NoSE k) ν W B d Z V a hwM hwell hz hV hbits).mpr ha⟩
    · rintro ⟨A,hA⟩
      have hsem:=actualRawVerifierFormula_semI (F (rawInputs M V A)) H (rawInputs M V A) ν
      obtain ⟨N,h⟩:=hsem.mp hA
      obtain ⟨cap,hA_len,hmark,_,_,_⟩:=h.2.2.2
      have hn : A.val≠[] := by
        intro he;change A.val.length=(show Nat from cap)+1+1 at hA_len
        simp [he] at hA_len
      obtain ⟨a,ha⟩:=std_assignment_markI A hn
      subst A
      exact ⟨a,(std_actualRawParser_agreementI X Y p (native_NoSE k) ν W B d Z V a hwM hwell hz hV hbits).mp hA⟩
  rw [hraw,hbridge]
  constructor
  · rintro ⟨T,hT,hformula⟩
    have he:=(std_evalI ν (replaceTrace M s T) p).mp hformula
    rw [std_replaceTrace_exactI X Y T] at he
    exact ⟨T.val,(PaperI.LiveProof.valid_native_formula_exact hp).mp he⟩
  · rintro ⟨T,hT⟩
    have hformula := (PaperI.LiveProof.valid_native_formula_exact hp).mpr hT
    have hbody:=(PaperI.LiveProof.dynamic_body_local k C.q input.length t X.val T (mark input)).mp hformula.2
    obtain ⟨raw,hraw,_⟩:=marker_split hbody.2.2.1 hbody.2.2.2.1
    let TT : M.Str:=⟨T,hraw.symm ▸ std_mark_canon raw⟩
    refine ⟨TT,hbody.2.2.1,?_⟩
    apply (std_evalI ν (replaceTrace M s TT) p).mpr
    rw [std_replaceTrace_exactI X Y TT]
    exact hformula

/-- The exact uniform common-capacity standard wrapper (the same raw word
as the bounded model emitter, rather than an unrelated prefix CNF). -/
noncomputable def commonNativeCompiler (k : Kind) (q : Nat) (E input : Word) (t : Nat) : Word :=
  let W:=nativePrefixSize k q input.length t
  let p:=PaperI.RankFormula.validNativeTraceFormula k
  let d:=formulaDepth p
  let B:=majorant k q E input t^fanDegree p
  let U:=W+span B d+B+8
  let N:=U+2+U*U
  let L:=5+N+(U*(N+3)+U*(U*U))+6
  let D:=L+N+U
  encodeCNF (descriptorCNF (selectedTable W B d D L (prefixExpr k q E input t)))

theorem std_commonU_value (W B d : Nat) :
    (show Nat from commonU M W B d)=W+span B d+B+8 := by
  change W+(show Nat from mspan M B d)+B+(show Nat from nv M 8)=_
  rw [std_spanI,std_nvI]

theorem std_commonName_value (U : Nat) : (show Nat from commonName M U)=U+2+U*U := by
  change U+(show Nat from nv M 2)+U*U=_
  rw [std_nvI]

theorem std_commonLen_value (U : Nat) :
    (show Nat from commonLen M U)=5+(U+2+U*U)+(U*((U+2+U*U)+3)+U*(U*U))+6 := by
  change (show Nat from nv M 5)+(show Nat from commonName M U)+(U*((show Nat from commonName M U)+(show Nat from nv M 3))+U*(U*U))+(show Nat from nv M 6)=_
  rw [std_nvI,std_commonName_value,std_nvI,std_nvI]

theorem std_commonD_value (U : Nat) :
    (show Nat from commonD M U)=(show Nat from commonLen M U)+(U+2+U*U)+U := by
  change (show Nat from commonLen M U)+(show Nat from commonName M U)+U=_
  rw [std_commonName_value]

theorem commonNativeCompiler_exactI (k : Kind) (C : Code) (X : M.Str) (input : Word) (t : Nat)
    (hp : parseMarked k X.val=some C) :
    (∃ a : Word,RawParser.verify (commonNativeCompiler k C.q X.val input t) (mark a)=true)↔
      ∃ T : Word,checkPackedTrace k X.val (mark input) t T=true := by
  let Y : M.Str:=⟨mark input,std_mark_canon input⟩
  let s:=stdStrings X Y
  let W:=nativePrefixSize k C.q input.length t
  let ν : NEnv M:=PaperI.RankFormula.dynamicEnv C.q (width C.q) input.length t
  let p:=PaperI.RankFormula.validNativeTraceFormula k
  let d:=formulaDepth p
  let S:=majorant k C.q X.val input t
  let B:=S^fanDegree p
  have hS : 2≤S := by unfold S majorant;omega
  have hW : W≤S := by unfold W S majorant;omega
  have hq : C.q≤S := by unfold S majorant;omega
  have hw : width C.q≤S := by unfold S majorant;omega
  have hm : input.length≤S := by unfold S majorant;omega
  have ht : t≤S := by unfold S majorant;omega
  have hX : X.val.length≤S := by unfold S majorant;omega
  have hY : Y.val.length≤S := by change (mark input).length≤S;unfold S majorant;omega
  have hσ : ∀ j,M.le (M.length (s j)) S := by
    intro j;change (s j).val.length≤S
    unfold s stdStrings
    split
    · exact hX
    · split
      · simp
      · exact hY
  have hν : ∀ j,(show Nat from ν j)≤S := by
    intro j;unfold ν PaperI.RankFormula.dynamicEnv;split <;> first | assumption | split <;> first | assumption | split <;> assumption
  have hfan : fanout (prefixExpr k C.q X.val input t)≤B := fanout_exp_bound X.val Y.val W S hS hW hX hY ν hν p
  obtain ⟨hwell,Z,V,hz,hV,hbits⟩:=prefix_raw_compilerI (F s) H s p (native_NoSE k) S W C.q (width C.q) input.length t hS hW hq hw hm ht hσ
  have heB : mpow M S (fanDegree p)=(show M.Num from B) := std_mpowI S _
  rw [heB] at hwell hz hV hbits
  have hwellStd : Well W B d (expand X.val Y.val W ν p) :=
    well_dimensions W B d _ (expand_atoms _ _ _ _ _) hfan (depth_expand _ _ _ _ _)
  have he:=std_emitted_word_exactI X Y p (native_NoSE k) ν W B d Z V hwell hwellStd hz hV hbits
  have he' : V.val=commonNativeCompiler k C.q X.val input t := by
    rw [he]
    simp only [commonNativeCompiler,std_commonD_value,std_commonLen_value,std_commonU_value]
    rfl
  rw [←he']
  exact std_native_emitter_parser_traceI k C X input t B Z V hp hfan hwell hz hV hbits

/-- Direct finite standard equivalence for every marked assignment on the
exact uniform common-capacity compiler's raw word. -/
theorem commonNativeCompiler_literal_exactI (k : Kind) (C : Code) (X : M.Str) (input : Word) (t : Nat)
    (a : Word) :
    let n:=PaperI.RankFormula.dynamicEnv C.q (width C.q) input.length t
    let V:=commonNativeCompiler k C.q X.val input t
    Eval listModel n (fun i=>if i=0 then V else mark a) actualRawVerifierFormula↔
      RawParser.verify V (mark a)=true := by
  let Y : M.Str:=⟨mark input,std_mark_canon input⟩
  let s:=stdStrings X Y
  let W:=nativePrefixSize k C.q input.length t
  let ν : NEnv M:=PaperI.RankFormula.dynamicEnv C.q (width C.q) input.length t
  let p:=PaperI.RankFormula.validNativeTraceFormula k
  let d:=formulaDepth p
  let S:=majorant k C.q X.val input t
  let B:=S^fanDegree p
  have hS : 2≤S := by unfold S majorant;omega
  have hW : W≤S := by unfold W S majorant;omega
  have hq : C.q≤S := by unfold S majorant;omega
  have hw : width C.q≤S := by unfold S majorant;omega
  have hm : input.length≤S := by unfold S majorant;omega
  have ht : t≤S := by unfold S majorant;omega
  have hX : X.val.length≤S := by unfold S majorant;omega
  have hY : Y.val.length≤S := by change (mark input).length≤S;unfold S majorant;omega
  have hσ : ∀ j,M.le (M.length (s j)) S := by
    intro j;change (s j).val.length≤S
    unfold s stdStrings
    split
    · exact hX
    · split
      · simp
      · exact hY
  have hν : ∀ j,(show Nat from ν j)≤S := by
    intro j;unfold ν PaperI.RankFormula.dynamicEnv;split <;> first | assumption | split <;> first | assumption | split <;> assumption
  have hfan : fanout (prefixExpr k C.q X.val input t)≤B := fanout_exp_bound X.val Y.val W S hS hW hX hY ν hν p
  obtain ⟨hwell,Z,V,hz,hV,hbits⟩:=prefix_raw_compilerI (F s) H s p (native_NoSE k) S W C.q (width C.q) input.length t hS hW hq hw hm ht hσ
  have heB : mpow M S (fanDegree p)=(show M.Num from B) := std_mpowI S _
  rw [heB] at hwell hz hV hbits
  have hwellStd : Well W B d (expand X.val Y.val W ν p) :=
    well_dimensions W B d _ (expand_atoms _ _ _ _ _) hfan (depth_expand _ _ _ _ _)
  have he:=std_emitted_word_exactI X Y p (native_NoSE k) ν W B d Z V hwell hwellStd hz hV hbits
  have he' : V.val=commonNativeCompiler k C.q X.val input t := by
    rw [he]
    simp only [commonNativeCompiler,std_commonD_value,std_commonLen_value,std_commonU_value]
    rfl
  let A : M.Str:=⟨mark a,std_mark_canon a⟩
  have hparser:=std_actualRawParser_agreementI X Y p (native_NoSE k) ν W B d Z V a hwell hwellStd hz hV hbits
  have heval:=std_evalI ν (rawInputs M V A) actualRawVerifierFormula
  have henv : (fun i=>(rawInputs M V A i).val)=(fun i=>if i=0 then V.val else mark a) := by
    funext i
    unfold rawInputs
    split <;> rfl
  rw [henv] at heval
  have hh:=heval.symm.trans hparser
  rw [he'] at hh
  exact hh

#print axioms std_nvI
#print axioms std_mpowI
#print axioms std_spanI
#print axioms std_strictI
#print axioms std_termI
#print axioms std_evalI
#print axioms stdStrings_exact
#print axioms std_rowField_equivI
#print axioms recRaw_coreI
#print axioms std_selected_row_commonI
#print axioms std_rowsI
#print axioms std_tableCoord_equivI
#print axioms std_mark_canon
#print axioms std_tableWire_canon
#print axioms std_encodeCNF_canon
#print axioms std_table_exactI
#print axioms std_emitted_word_exactI
#print axioms std_selected_fieldsI
#print axioms std_record_clause_satI
#print axioms std_physical_rows_satI
#print axioms std_selected_row_namesI
#print axioms std_descriptor_widthI
#print axioms std_global_assignment_widthI
#print axioms std_global_verifier_cnfI
#print axioms wordVal_mark_cnfI
#print axioms std_actualRawParser_agreementI
#print axioms std_assignment_markI
#print axioms std_replaceTrace_exactI
#print axioms std_native_emitter_parser_traceI
#print axioms std_commonU_value
#print axioms std_commonName_value
#print axioms std_commonLen_value
#print axioms std_commonD_value
#print axioms commonNativeCompiler_exactI
#print axioms commonNativeCompiler_literal_exactI
end PaperI.PrefixStandard
