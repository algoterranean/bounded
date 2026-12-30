import TV0ActualPair
import PaperIVMCVPEmitter1097

namespace ATG.PaperIVChartInvariant1098
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1083 ATG.PaperIVMCVPEmitter1097
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def LayerBit (M:Model)(Y:M.Str)(z x:M.Num):Prop := M.bit (pairM M (M.mul z (nv M 2)) x) Y
def layerE (z:E):E:=mul z (numeral 2)
def railM (M:Model)(i:M.Num)(j:Nat):M.Num:=M.add (M.mul i (nv M 4)) (nv M j)
def railE (i:E)(j:Nat):E:=add (mul i (numeral 4)) (numeral j)
def Pos (M:Model)(Y:M.Str)(z i:M.Num):Prop:=LayerBit M Y z (railM M i 1)
def Neg (M:Model)(Y:M.Str)(z i:M.Num):Prop:=LayerBit M Y z (railM M i 0)
def posE (z i:E):P:=bit (pairE (layerE z) (railE i 1)) 0
def negE (z i:E):P:=bit (pairE (layerE z) (railE i 0)) 0

structure ChartTrace (M:Model)(m:M.Num)(s:SEnv M)(Y:M.Str):Prop where
  init : ∀ i,M.le i m→(Pos M Y M.zero i↔i=M.zero)∧(Neg M Y M.zero i↔i≠M.zero)
  hold : ∀ z,strict M z m→∀ i,M.le i m→i≠suc M z→
    (Pos M Y (suc M z) i↔Pos M Y z i)∧(Neg M Y (suc M z) i↔Neg M Y z i)
  andStep : ∀ z,strict M z m→∀ a b c,M.le a m→M.le b m→M.le c m→
    Triple M m z a b c s→M.bit z (s 3)→
      (Pos M Y (suc M z) c↔Pos M Y z a∧Pos M Y z b)∧
      (Neg M Y (suc M z) c↔(Neg M Y z a∧Neg M Y z b)∨(Neg M Y z a∧Pos M Y z b)∨(Pos M Y z a∧Neg M Y z b))
  xorStep : ∀ z,strict M z m→∀ a b c,M.le a m→M.le b m→M.le c m→
    Triple M m z a b c s→¬M.bit z (s 3)→
      (Pos M Y (suc M z) c↔(Pos M Y z a∧Neg M Y z b)∨(Neg M Y z a∧Pos M Y z b))∧
      (Neg M Y (suc M z) c↔(Pos M Y z a∧Pos M Y z b)∨(Neg M Y z a∧Neg M Y z b))

def stageCorrect (M:Model)(m z:M.Num)(s:SEnv M)(Y:M.Str):Prop :=
  Pos M Y z M.zero∧
  (∀ i,M.le i m→(Pos M Y z i↔¬Neg M Y z i))∧
  ∀ k,strict M k z→∀ a b c,M.le a m→M.le b m→M.le c m→Triple M m k a b c s→
    (M.bit k (s 3)→(Pos M Y z c↔Pos M Y z a∧Pos M Y z b))∧
    (¬M.bit k (s 3)→(Pos M Y z c↔Xor (Pos M Y z a) (Pos M Y z b)))

def traceEnv {M:Model}(Y:M.Str)(s:SEnv M):SEnv M:=fun i=>if i=0 then Y else s (i-1)

def xorE (a b:P):P :=
  or (and a (PaperI.NativeFormula.not b)) (and (PaperI.NativeFormula.not a) b)

def stageFormula : Formula :=
  let z:=free 0
  let m:=free 1
  (and (posE z zero)
    (and (all m fun i=>iff (posE z i) (PaperI.NativeFormula.not (negE z i)))
      (all z fun k=>imp (lt k z) (all m fun a=>all m fun b=>all m fun c=>
        imp (and (table m k a 1) (and (table m k b 2) (table m k c 3)))
          (and (imp (bit k 4) (iff (posE z c) (and (posE z a) (posE z b))))
            (imp (PaperI.NativeFormula.not (bit k 4)) (iff (posE z c) (xorE (posE z a) (posE z b))))))))) 0

theorem stage_formula_sem (M:Model)(n:NEnv M)(s:SEnv M)(Y:M.Str):
    Eval M n (traceEnv Y s) stageFormula↔stageCorrect M (n 1) (n 0) s Y:=by
  simp only [stageFormula,stageCorrect,traceEnv,posE,negE,railE,Pos,Neg,railM,LayerBit,layerE,table,tableM,Triple,index,indexM,dim,
    xorE,Xor,free,zero,one,add,mul,succ,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,imp,iff,all,Eval,evalTerm,push,pairE,pairT_model,evalNatTerm_generic,numeral,nv,strict,suc,
    Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (3:Nat)≠0 by decide,show (4:Nat)≠0 by decide,if_false,if_true]
  constructor
  · rintro ⟨hc,hcomp,hcorrect⟩
    refine ⟨hc,?_,?_⟩
    · intro i hi
      exact ⟨(hcomp i hi).1,(hcomp i hi).2⟩
    · intro k hk a b c ha hb hc ht
      have h:=hcorrect k hk.1 hk a ha b hb c hc ht
      exact ⟨fun g=>⟨(h.1 g).1,(h.1 g).2⟩,fun g=>⟨(h.2 g).1,(h.2 g).2⟩⟩
  · rintro ⟨hc,hcomp,hcorrect⟩
    refine ⟨hc,?_,?_⟩
    · intro i hi
      exact ⟨(hcomp i hi).mp,(hcomp i hi).mpr⟩
    · intro k _ hk a ha b hb c hc ht
      have h:=hcorrect k hk a b c ha hb hc ht
      exact ⟨fun g=>⟨(h.1 g).mp,(h.1 g).mpr⟩,fun g=>⟨(h.2 g).mp,(h.2 g).mpr⟩⟩

theorem and_comp_logic (p q:Prop): (¬p∧¬q↔¬((p∧q)∨(p∧¬q)∨(¬p∧q))) :=by tauto
theorem xor_comp_logic (p q:Prop): ((¬p∧q)∨(p∧¬q)↔¬((¬p∧¬q)∨(p∧q))) :=by tauto
theorem xor_pos_logic (p q:Prop): ((¬p∧q)∨(p∧¬q)↔Xor (¬p) (¬q)) :=by unfold Xor;tauto

theorem trace_stage_correct (M:Model)(HV:Satisfies M V0.Axiom)(m:M.Num)(s:SEnv M)(hWF:GateWF M m m s)
    (ha:AcyclicRows M m s)(Y:M.Str)(hT:ChartTrace M m s Y):stageCorrect M m m s Y:=by
  let ss:=traceEnv Y s
  let F:=basic_facts M HV ss
  let n:NEnv M:=fun _=>m
  have h0:stageCorrect M m M.zero s Y:=by
    refine ⟨((hT.init _ (F.B9 _)).1).mpr rfl,?_,?_⟩
    · intro i hi
      obtain ⟨hp,hn⟩:=hT.init i hi
      rw [hp,hn]
      exact not_not.symm
    · intro k hk
      exact False.elim (hk.2 (F.B7 _ _ hk.1 (F.B9 _)))
  have hs(z:M.Num)(hz:strict M z m)(h:stageCorrect M m z s Y):stageCorrect M m (suc M z) s Y:=by
    obtain ⟨hchart,hcomp,hcorrect⟩:=h
    have stable(i:M.Num)(hi:M.le i z):Pos M Y (suc M z) i↔Pos M Y z i:=by
      have him:=le_trans F HV ss _ _ _ hi hz.1
      exact (hT.hold z hz i him (fun he=>not_suc_le_self F z (he ▸ hi))).1
    have hchart':Pos M Y (suc M z) M.zero:=(stable _ (F.B9 _)).mpr hchart
    have hcomp'(i:M.Num)(hi:M.le i m):Pos M Y (suc M z) i↔¬Neg M Y (suc M z) i:=by
      by_cases he:i=suc M z
      · subst i
        obtain ⟨a,b,c,ha',hb',hc',htr,_⟩:=hWF z hz
        obtain ⟨_,_,hc⟩:=ha z hz a b c ha' hb' hc' htr
        subst c
        by_cases hg:M.bit z (s 3)
        · obtain ⟨hp,hn⟩:=hT.andStep z hz a b (suc M z) ha' hb' hc' htr hg
          rw [hp,hn,hcomp a ha',hcomp b hb']
          exact and_comp_logic _ _
        · obtain ⟨hp,hn⟩:=hT.xorStep z hz a b (suc M z) ha' hb' hc' htr hg
          rw [hp,hn,hcomp a ha',hcomp b hb']
          exact xor_comp_logic _ _
      · obtain ⟨hp,hn⟩:=hT.hold z hz i hi he
        rw [hp,hn]
        exact hcomp i hi
    refine ⟨hchart',hcomp',?_⟩
    intro k hk a b c ha' hb' hc' htr
    have hkz:M.le k z:=(F.B11 _ _).mpr hk
    have hkm:strict M k m:=le_strict_trans F HV ss _ _ _ hkz hz
    obtain ⟨hak,hbk,hck⟩:=ha k hkm a b c ha' hb' hc' htr
    have haz:=le_trans F HV ss _ _ _ hak hkz
    have hbz:=le_trans F HV ss _ _ _ hbk hkz
    by_cases ke:k=z
    · subst k
      constructor
      · intro hg
        rw [(hT.andStep z hz a b c ha' hb' hc' htr hg).1,stable a haz,stable b hbz]
      · intro hg
        rw [(hT.xorStep z hz a b c ha' hb' hc' htr hg).1,stable a haz,stable b hbz]
        rw [hcomp a ha',hcomp b hb']
        exact xor_pos_logic _ _
    · have hkz':strict M k z:=⟨hkz,ke⟩
      have hcz:M.le c z:=hck.symm ▸ suc_le_of_strict F _ _ hkz'
      rw [stable c hcz,stable a haz,stable b hbz]
      exact hcorrect k hkz' a b c ha' hb' hc' htr
  exact (stage_formula_sem M (push m n) s Y).mp
    (bounded_induction F HV stageFormula n ss m ((stage_formula_sem M (push M.zero n) s Y).mpr h0)
      (fun z hz h=>(stage_formula_sem M (push (suc M z) n) s Y).mpr
        (hs z hz ((stage_formula_sem M (push z n) s Y).mp h))))

def projectChartFormula : Formula :=
  (or (eq (free 0) (succ (free 1))) (and (le (free 0) (free 1)) (posE (free 1) (free 0)))) 0

theorem project_chart (M:Model)(HV:Satisfies M V0.Axiom)(Y:M.Str)(m:M.Num)
    (hchart:Pos M Y m M.zero):∃ W,VLayout M m W ∧
      ∀ i,M.le i m→(M.bit i W↔Pos M Y m i):=by
  let s:SEnv M:=fun _=>Y
  let F:=basic_facts M HV s
  let B:=suc M (suc M m)
  obtain ⟨W,hL,h⟩:=comprehension_of_satisfies M HV projectChartFormula (fun _=>m) s B
  have hb(u:M.Num)(hu:strict M u B):M.bit u W↔u=suc M m∨(M.le u m∧Pos M Y m u):=by
    simpa [projectChartFormula,posE,railE,Pos,railM,LayerBit,layerE,free,zero,one,add,mul,succ,eq,le,bit,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,Eval,evalTerm,push,pairE,pairT_model,
      evalNatTerm_generic,numeral,nv,suc,s] using h u hu
  have hm:M.bit (suc M m) W:=(hb _ ((F.B11 _ _).mp (le_refl F _))).mpr (Or.inl rfl)
  have hp(i:M.Num)(hi:M.le i m):M.bit i W↔Pos M Y m i:=by
    have hs:strict M i (suc M m):=(F.B11 _ _).mp hi
    rw [hb _ ((F.B11 _ _).mp hs.1)]
    exact ⟨fun h=>(h.resolve_left hs.2).2,fun h=>Or.inr ⟨hi,h⟩⟩
  exact ⟨W,⟨hL,hm,(hp _ (F.B9 _)).mpr hchart⟩,hp⟩

theorem chart_witness_of_trace (M:Model)(HV:Satisfies M V0.Axiom)(m:M.Num)(s:SEnv M)
    (hWF:GateWF M m m s)(ha:AcyclicRows M m s)(Y:M.Str)(hT:ChartTrace M m s Y):
    ∃ W,GateWitness M m m s W:=by
  have h:=trace_stage_correct M HV m s hWF ha Y hT
  obtain ⟨W,hW,hbits⟩:=project_chart M HV Y m h.1
  refine ⟨W,hW,?_⟩
  intro k hk a b c ha' hb' hc' htr
  obtain ⟨h1,h2⟩:=h.2.2 k hk a b c ha' hb' hc' htr
  unfold GateSem
  by_cases hg:M.bit k (s 3)
  · rw [if_pos hg,hbits _ hc',hbits _ ha',hbits _ hb']
    exact h1 hg
  · rw [if_neg hg,hbits _ hc',hbits _ ha',hbits _ hb']
    exact h2 hg

#print axioms stage_formula_sem
#print axioms trace_stage_correct
#print axioms project_chart
#print axioms chart_witness_of_trace
end ATG.PaperIVChartInvariant1098
