import PaperISparseClosure1074
import StandardV0

namespace PaperI.SparseStandard1074
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
open PaperI.InvalidSearchTrace PaperI.SparseEnumeration1072 PaperI.SparseRecord1074
open PaperI.SparsePair1073 PaperI.SparseSyntax1074 PaperI.SparseClosure1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open ATG.PaperII.Loader
open ATG.PaperII.FairProducer (iterate)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem literalBits_exact (w F:Bits)(j:Nat)(ν:NEnv listModel)(σ:SEnv listModel)(h:σ 0=F):
    Eval listModel ν σ (literalBits w j)↔∀ k<w.length,F.getD (j+k) false=w.getD k false:=by
  induction w generalizing j with
  | nil=>simp [literalBits,Eval]
  | cons b w ih=>
    rw [literalBits,Eval,ih]
    have hb:Eval listModel ν σ (if b then .bit (natTerm j) 0 else .not (.bit (natTerm j) 0))↔F.getD j false=b:=by
      cases b with
      | false=>
        change ¬(σ 0).getD (evalTerm listModel ν σ (natTerm j)) false=true↔_
        rw [eval_natTerm,h]
        cases F.getD j false <;>decide
      | true=>
        change (σ 0).getD (evalTerm listModel ν σ (natTerm j)) false=true↔_
        rw [eval_natTerm,h]
    rw [hb]
    constructor
    · rintro ⟨h0,h1⟩ k hk
      cases k with
      | zero=>simpa using h0
      | succ k=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h1 k (by simp at hk;omega)
    · intro h
      exact ⟨by simpa using h 0 (by simp), fun k hk=>by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (k+1) (by simp;omega)⟩

theorem literal_exact (w F:Bits)(ν:NEnv listModel)(σ:SEnv listModel)(h:σ 0=F):
    Eval listModel ν σ (literalWord w)↔F=w:=by
  unfold literalWord
  change (σ 0).length=evalTerm listModel ν σ (natTerm w.length)∧Eval listModel ν σ (literalBits w 0)↔_
  rw [eval_natTerm,h,literalBits_exact w F 0 ν σ h]
  constructor
  · rintro ⟨hl,hb⟩
    apply List.ext_getElem hl
    intro i hi hwi
    have hh:=hb i hwi
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hwi] using hh
  · rintro rfl
    exact ⟨rfl,by simp⟩

theorem std_eval (p:Formula)(ν:NEnv stdCanonical)(σ:SEnv stdCanonical):
    Eval stdCanonical ν σ p↔Eval listModel ν (fun j=>(σ j).val) p:=std_absoluteness p ν σ

theorem std_lit (R:stdCanonical.Str)(w:Bits):Lit stdCanonical R w↔R.val=w:=by
  unfold Lit
  rw [std_eval]
  exact literal_exact _ _ _ _ rfl

theorem std_pow (x:Nat)(d:Nat):powM stdCanonical x d=x^d:=by
  induction d with
  | zero=>rfl
  | succ d ih=>change x*(show Nat from powM stdCanonical x d)=x^(d+1);rw [ih,pow_succ,Nat.mul_comm]

theorem std_clk (n c s:Nat):clk stdCanonical n c s=c*(n+2)^s:=by
  change c*(show Nat from powM stdCanonical (n+2) s)=_
  rw [std_pow]
theorem std_rclk (n a:Nat):rclk stdCanonical n a=(n+2)^a:=std_pow _ _

theorem bad_state (E f:Bits)(T:Nat)(hp:parseMarked .search E=none):
    stateAt E f T=effectiveQ E+1:=by
  unfold stateAt
  have h:∀ n,iterate (step .search (traceMachine .search E) f) (initial .search (traceMachine .search E) T) n=initial .search (traceMachine .search E) T:=by
    intro n
    induction n with
    | zero=>rfl
    | succ n ih=>rw [iterate,ih,invalid_machine_initial_freeze hp]
  rw [h]
  simp [effectiveQ,traceMachine,hp,initial,codeQ]

theorem canonical_candidate (E:stdCanonical.Str):
    ∃ e:Bits,parseMarked .search E.val=machine e:=by
  rcases E.property with h|h
  · refine ⟨[],?_⟩
    rw [h]
    rfl
  · let e:=E.val.take (E.val.length-1)
    have hn:E.val.length≠0:=by intro h0;have hh:=List.length_eq_zero_iff.mp h0;rw [hh] at h;contradiction
    have hl:E.val.length=(E.val.length-1)+1:=by omega
    have hb:bitAt E.val (E.val.length-1):=by
      unfold bitAt
      rw [List.getD_eq_getElem?_getD,←List.getLast?_eq_getElem?] 
      simp [h]
    have he:=(PaperI.HardNative.marked_of_length_bit E.val _ hl hb).1
    refine ⟨e,?_⟩
    rw [he]
    rfl

theorem diagonal_state (s:Nat)(E:stdCanonical.Str)(c:Nat)(hc:0<c):
    ∃ F:Bits,¬(stateAt E.val F (c*(F.length+2)^s)=effectiveQ E.val∨
      stateAt E.val F (c*(F.length+2)^s)=effectiveQ E.val+1)∨
      ¬((stateAt E.val F (c*(F.length+2)^s)=effectiveQ E.val)↔D s F=true):=by
  obtain ⟨e,he⟩:=canonical_candidate E
  obtain ⟨f,hf⟩:=diagonal_failure s e c hc
  refine ⟨f,?_⟩
  let t:=c*(f.length+2)^s
  cases hp:parseMarked .search E.val with
  | none=>
    have hm:machine e=none:=he.symm.trans hp
    have hn:result e f t=initial .search none t:=by
      unfold result
      rw [hm]
      have ht:∀ (x:Config) (j:Nat),iterate (step .search none f) x j=x:=by
        intro x j;induction j with
        | zero=>rfl
        | succ j ih=>rw [iterate,ih];rfl
      exact ht _ _
    have hterm:term e f t:=by simp [term,hm,hn,codeQ,initial]
    have hy:yes e f t=false:=by simp [yes,hm,hn,codeQ,initial]
    change ¬term e f t∨yes e f t≠D s f at hf
    rw [hy] at hf
    have hd:D s f=true:=by cases h:D s f <;>simp_all
    right
    rw [bad_state _ _ _ hp,hd]
    simp
  | some C=>
    have hm:machine e=some C:=he.symm.trans hp
    have hq:effectiveQ E.val=C.q:=by rw [effectiveQ,traceMachine_valid hp];rfl
    have hstate:stateAt E.val f t=(result e f t).state:=by simp [stateAt,result,traceMachine_valid hp,hm]
    change ¬term e f t∨yes e f t≠D s f at hf
    change ¬(_∨_)∨¬(_↔_)
    rw [hstate,hq]
    unfold term yes at hf
    rw [hm] at hf
    change ¬(C.q≤(result e f t).state)∨_ at hf
    rcases hf with h|h
    · left;omega
    · right
      intro hh
      apply h
      cases hv:D s f <;>simp_all [codeQ]

theorem std_guard_mark (F:Bits):Guard stdCanonical ⟨mark F,Or.inr (by simp [mark])⟩:=by
  exact ⟨F.length,by simp [stdCanonical,mark],by simp [stdCanonical,mark],by simp [stdCanonical,mark,ATG.NonstandardStrings.rawBit,List.getD_eq_getElem?_getD,List.getElem?_append_right]⟩

theorem std_record (E Z F:stdCanonical.Str)(q b n t:Nat):
    ValidRecord stdCanonical q b n t E Z F↔
      Eval listModel (dynamicEnv q b n t) (traceStrings E.val Z.val F.val) record:=by
  unfold ValidRecord
  rw [std_eval]
  have he:(fun j=>(dynSEnv stdCanonical E Z F j).val)=traceStrings E.val Z.val F.val:=by
    funext j
    by_cases a:j=0 <;>by_cases b:j=1 <;>simp [dynSEnv,traceStrings,a,b]
  rw [he]
  rfl

theorem std_flag (E Z F:stdCanonical.Str)(q b n t:Nat)(v:Bool):
    Verdict stdCanonical q b n t E Z F v↔
      Eval listModel (dynamicEnv q b n t) (traceStrings E.val Z.val F.val) (PaperI.SparseCutTrace1073.flag v):=by
  unfold Verdict
  rw [std_eval]
  have he:(fun j=>(dynSEnv stdCanonical E Z F j).val)=traceStrings E.val Z.val F.val:=by
    funext j
    by_cases a:j=0 <;>by_cases b:j=1 <;>simp [dynSEnv,traceStrings,a,b]
  rw [he]
  rfl

theorem standard_failure (s a:Nat)(R:Code)(href:Reference s R a)(E:stdCanonical.Str)(c:Nat)(hc:0<c):
    ∃ F:stdCanonical.Str,Failure stdCanonical s a E F ⟨markedCode .search R,Or.inr (by unfold markedCode mark; rw [List.getLast?_append];rfl)⟩ c:=by
  obtain ⟨f,hbad⟩:=diagonal_state s E c hc
  let F:stdCanonical.Str:=⟨mark f,Or.inr (by simp [mark])⟩
  let Rm:stdCanonical.Str:=⟨markedCode .search R,Or.inr (by unfold markedCode mark; rw [List.getLast?_append];rfl)⟩
  let t:=c*(f.length+2)^s
  let u:=(f.length+2)^a
  let q:=effectiveQ E.val
  let r:=effectiveQ Rm.val
  obtain ⟨z,hz,hzc⟩:=record_exists E.val f t
  obtain ⟨w,hw,hwc⟩:=record_exists Rm.val f u
  let Z:stdCanonical.Str:=⟨z,hzc⟩
  let W:stdCanonical.Str:=⟨w,hwc⟩
  have hp:parseMarked .search Rm.val=some R:=serialize_exact _ _ href.1
  have hr:r=R.q:=by rw [show r=effectiveQ Rm.val from rfl,effectiveQ,traceMachine_valid hp];rfl
  have hstate:stateAt Rm.val f u=if D s f then r else r+1:=by
    rw [stateAt,traceMachine_valid hp,hr]
    exact href.2.2 f
  have hzv (v:Bool):Verdict stdCanonical q (width q) f.length t E Z F v↔stateAt E.val f t=if v then q else q+1:=
    (std_flag _ _ _ _ _ _ _ _).trans (actual_flag _ _ _ _ ((record_exact _ _ _ _).mp hz) v)
  have hwv (v:Bool):Verdict stdCanonical r (width r) f.length u Rm W F v↔stateAt Rm.val f u=if v then r else r+1:=
    (std_flag _ _ _ _ _ _ _ _).trans (actual_flag _ _ _ _ ((record_exact _ _ _ _).mp hw) v)
  refine ⟨F,q,width q,r,width r,f.length,Z,W,?_⟩
  rw [std_clk,std_rclk]
  refine ⟨(std_record _ _ _ _ _ _ _).mpr hz,(std_record _ _ _ _ _ _ _).mpr hw,?_,?_⟩
  · unfold SparseSyntax1074.Term
    rw [hwv,hwv,hstate]
    cases D s f <;>simp
  · unfold SparseSyntax1074.Term
    rw [hzv,hzv,hwv,hstate]
    change ¬(_∨_)∨¬(_↔_)
    cases hd:D s f <;>simp [hd] at hbad ⊢ <;>exact hbad

theorem standard_H (s a:Nat)(R:Code)(href:Reference s R a)(ν:NEnv stdCanonical)(σ:SEnv stdCanonical):
    Holds stdCanonical ν σ (H s a (markedCode .search R)):=by
  apply (H_sem _ _ _ _ _ _).mpr
  let ref:stdCanonical.Str:=⟨markedCode .search R,Or.inr (by unfold markedCode mark; rw [List.getLast?_append];rfl)⟩
  exact ⟨ref,(std_lit _ _).mpr rfl,fun E c hc=>standard_failure s a R href E c (Nat.pos_of_ne_zero hc)⟩

#print axioms literalBits_exact
#print axioms literal_exact
#print axioms std_eval
#print axioms std_lit
#print axioms std_pow
#print axioms std_clk
#print axioms std_rclk
#print axioms bad_state
#print axioms canonical_candidate
#print axioms diagonal_state
#print axioms std_guard_mark
#print axioms std_record
#print axioms std_flag
#print axioms standard_failure
#print axioms standard_H
end
end PaperI.SparseStandard1074
