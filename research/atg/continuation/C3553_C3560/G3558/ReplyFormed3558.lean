import FormedHeader3558
import TruePrefix3526

namespace G3510
open G3494 G3502 ATG.TwoSorted ATG.StandardV0 ATG.BinaryPVConcreteBridge
open ATG.BinaryPVFormation ATG.CanonicalStrings ATG.NonstandardStrings
open PaperI.Native PaperI.ActualDecisionSyntax PaperI.StandardClocked PaperI.TransitionProof
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3500000

theorem prefixWord_rect_standard (x:Args 3)(ht:1≤(x 1).size)
    (hb:1≤(x 0).size)(hp:(x 1).size≤(x 0).size^(x 2).size):
    ClockRect stdCanonical (x 0).size (x 1).size (x 2).size (stdStr (evalTerm prefixWord x)):=by
  let b:Nat:=(x 0).size
  let t:Nat:=(x 1).size
  let d:Nat:=(x 2).size
  let W:=stdStr (evalTerm prefixWord x)
  have hrow (i j:Nat)(hi:i≤d)(hj:j≤t):
      CBit stdCanonical t W i j↔j=PaperI.capped b t i:=by
    exact prefixWord_row x i j hi hj
  have hlen:stdCanonical.length W=suc stdCanonical (carea stdCanonical t d):=by
    change (evalTerm prefixWord x).bits.length=(d+1)*(t+1)+1
    rw [Nat.size_eq_bits_len,prefixWord_length]
  have hmark:stdCanonical.bit (carea stdCanonical t d) W:=by
    change rawBit ((d+1)*(t+1)) (evalTerm prefixWord x).bits
    exact (prefixWord_bit x _).mpr ⟨by change (d+1)*(t+1)<(d+1)*(t+1)+1;omega,Or.inl rfl⟩
  have hpre:PrefixClock stdCanonical b t d W:=by
    refine ⟨hlen,hmark,ht,?_,?_,?_⟩
    · exact (hrow 0 1 (Nat.zero_le _) ht).mpr rfl
    · intro i hi
      have hv:PaperI.capped b t i≤t:=by rw [PaperI.capped_eq b t i hb ht];exact Nat.min_le_left _ _
      exact ⟨PaperI.capped b t i,hv,fun j hj=>hrow i j hi hj⟩
    · intro i hi hlt u hu v hv hbu hbv
      change Nat at i u v
      have hnext: i+1≤d:=by
        change i≤d∧i≠d at hlt
        omega
      have hU:u=PaperI.capped b t i:=(hrow i u hi hu).mp hbu
      have hV:v=PaperI.capped b t (i+1):=(hrow (i+1) v hnext hv).mp hbv
      change (b*u≤t∧v=b*u)∨(t≤b*u∧v=t)
      rw [hU,hV,PaperI.capped]
      by_cases h:b*PaperI.capped b t i≤t
      · exact Or.inl ⟨h,Nat.min_eq_right h⟩
      · have hh:t≤b*PaperI.capped b t i:=by omega
        exact Or.inr ⟨hh,Nat.min_eq_left hh⟩
  exact (rect_prefix stdCanonical b t d W).mpr
    ⟨hpre,(hrow d t (Nat.le_refl _) (Nat.le_refl _)).mpr ((PaperI.capped_clock_iff b t d hb ht).mpr hp).symm⟩

theorem formed_clock_replace (x:Args 3)(n t d:Nat)
    (hb:(x 0).size=n+2)(ht:(x 1).size=t)(hd:(x 2).size=d)
    (hpos:1≤t)(K:stdCanonical.Str)
    (h:Eval stdCanonical (clockNums stdCanonical n t d) (fun _=>K) PaperI.NativeFormula.clockFormula):
    Eval stdCanonical (clockNums stdCanonical n t d) (fun _=>stdStr (evalTerm prefixWord x)) PaperI.NativeFormula.clockFormula:=by
  have hpow:=packedClock_sound (by omega:1≤n+2) hpos ((std_clock_eval n t d K).mp h)
  have hrect:=prefixWord_rect_standard x (by rw [ht];exact hpos) (by rw [hb];omega)
    (by rw [hb,ht,hd];exact hpow)
  rw [hb,ht,hd] at hrect
  exact (clockRect_clockNums stdCanonical n t d _).mpr hrect

#print axioms prefixWord_rect_standard
#print axioms formed_clock_replace
end
end G3510

namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSharpSearch1071 ATG.BinaryPVIteration
open ATG.BinaryPVOpenInduction ATG.BinaryPVCut ATG.BinaryPVConcreteBridge
open ATG.TwoSorted ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.ActualDecisionSyntax PaperI.StandardClocked PaperI.StandardUDec
open PaperI.PrefixStandard G3494
noncomputable section
set_option maxHeartbeats 4000000

def qCarrier:Term 1:=shortCarrier (.var 0) qMag
def bCarrier:Term 1:=shortCarrier (inclusiveClock (.var 0)) bMag
def nCarrier:Term 1:=shortCarrier (.var 0) nMag

theorem qCarrier_exact {E:Nat}{C:PaperI.Native.Code}(hp:parseMarked .decision E.bits=some C):
    (evalTerm qCarrier (fun _:Fin 1=>E)).size=C.q:=by
  rw [qCarrier,shortCarrier_exact,qMag_exact hp]
  apply Nat.min_eq_left
  change C.q≤E.size
  rw [←Nat.size_eq_bits_len,parseMarked_length hp]
  omega

theorem bCarrier_exact {E:Nat}{C:PaperI.Native.Code}(hp:parseMarked .decision E.bits=some C):
    (evalTerm bCarrier (fun _:Fin 1=>E)).size=width C.q:=by
  rw [bCarrier,shortCarrier_exact,bMag_exact hp,inclusiveClock_exact]
  apply Nat.min_eq_left
  have hq:C.q≤E.size:=by rw [←Nat.size_eq_bits_len,parseMarked_length hp];omega
  have hw:width C.q≤C.q+1:=by
    rw [←width_size]
    exact Nat.size_le.mpr (Nat.lt_two_pow_self)
  change width C.q≤E.size+1
  omega

theorem nCarrier_exact {F:Nat}{raw:Bits}(h:F.bits=mark raw):
    (evalTerm nCarrier (fun _:Fin 1=>F)).size=raw.length:=by
  rw [nCarrier,shortCarrier_exact,nMag_exact h]
  apply Nat.min_eq_left
  change raw.length≤F.size
  rw [←Nat.size_eq_bits_len,h];simp [mark]

theorem eval_subst_std {n m:Nat}(s:Sub n m)(t:Term n)(x:Args m):
    evalTerm (substTerm s t) x=evalTerm t (fun i=>evalTerm (s i) x):=by
  calc
    evalTerm (substTerm s t) x=value standardStructure (substTerm s t) x:=(standard_value _ _).symm
    _=value standardStructure t (envSub standardStructure x s):=value_subst _ _ _ _
    _=evalTerm t (fun i=>evalTerm (s i) x):=by
      rw [standard_value]
      congr 1;funext i;exact standard_value _ _


#print axioms qCarrier_exact
#print axioms bCarrier_exact
#print axioms nCarrier_exact
#print axioms eval_subst_std
end
end G3510

namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSharpSearch1071 ATG.BinaryPVIteration
open ATG.BinaryPVOpenInduction ATG.BinaryPVCut ATG.BinaryPVConcreteBridge
open ATG.TwoSorted ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.ActualDecisionSyntax PaperI.StandardClocked PaperI.StandardUDec
open PaperI.PrefixStandard G3494
noncomputable section
set_option maxHeartbeats 4000000

-- Six input words indexed [a,Z,w,F,D,E].
def q6:Term 6:=substTerm (fun _=>.var 5) qMag
def b6:Term 6:=substTerm (fun _=>.var 5) bMag
def n6:Term 6:=substTerm (fun _=>.var 3) nMag
def t6:Term 6:=substTerm ![q6,b6,n6,.var 1] timeMag
def QT6:Term 6:=substTerm (fun _=>.var 5) qCarrier
def BT6:Term 6:=substTerm (fun _=>.var 5) bCarrier
def NT6:Term 6:=substTerm (fun _=>.var 3) nCarrier
def TT6:Term 6:=shortCarrier (.var 1) t6
def BClock6:Term 6:=.app clockAdd ![NT6,two]
def KT6:Term 6:=substTerm ![BClock6,TT6,.var 4] prefixWord
def replyTerms:Fin 7→Term 6:=![TT6,QT6,BT6,NT6,.var 1,KT6,.var 0]

def replyActual (l:Lead)(c:Challenge)(Z a:Nat):Reply:=
  let x:=sixEnv l.E l.D c.F c.w Z a
  ⟨evalTerm TT6 x,evalTerm QT6 x,evalTerm BT6 x,evalTerm NT6 x,Z,evalTerm KT6 x,a⟩

theorem replyTerms_exact (l:Lead)(c:Challenge)(Z a:Nat):
    (fun j=>evalTerm (replyTerms j) (sixEnv l.E l.D c.F c.w Z a))=
      replyVec (replyActual l c Z a):=by
  funext j;fin_cases j <;> rfl

theorem replyActual_fields (l:Lead)(c:Challenge)(r:Reply)(v:Bool)(h:actualTerminal l c r v):
    (replyActual l c r.Z r.a).T.size=r.T.size∧
    (replyActual l c r.Z r.a).Q.size=r.Q.size∧
    (replyActual l c r.Z r.a).B.size=r.B.size∧
    (replyActual l c r.Z r.a).N.size=r.N.size:=by
  obtain ⟨C,raw,hparse,hq,hb,hF,hn,hl⟩:=actual_trace_len h
  change parseMarked .decision l.E.bits=some C at hparse
  change c.F.bits=mark raw at hF
  let x:=sixEnv l.E l.D c.F c.w r.Z r.a
  have hqM:evalTerm q6 x=C.q:=by rw [q6,eval_subst_std];exact qMag_exact hparse
  have hbM:evalTerm b6 x=width C.q:=by rw [b6,eval_subst_std];exact bMag_exact hparse
  have hnM:evalTerm n6 x=raw.length:=by rw [n6,eval_subst_std];exact nMag_exact hF
  have he:(fun j=>evalTerm (![q6,b6,n6,.var 1] j) x)=![C.q,width C.q,raw.length,r.Z]:=by
    funext j;fin_cases j <;> first | rfl | exact hqM | exact hbM | exact hnM
  have hl':r.Z.size=nativeTraceLen C.q raw.length r.T.size:=by
    rw [←hq,←hn,←Nat.size_eq_bits_len];exact hl
  have htM:evalTerm t6 x=r.T.size:=by rw [t6,eval_subst_std,he];exact timeMag_exact _ _ _ _ hl'
  have hp:r.T.size≤r.Z.size:=hl'.symm ▸ traceLen_pays C.q raw.length r.T.size
  change (evalTerm TT6 x).size=r.T.size∧(evalTerm QT6 x).size=r.Q.size∧
    (evalTerm BT6 x).size=r.B.size∧(evalTerm NT6 x).size=r.N.size
  refine ⟨?_,?_,?_,?_⟩
  · rw [TT6,shortCarrier_exact,htM];exact Nat.min_eq_left hp
  · rw [QT6,eval_subst_std,hq];exact qCarrier_exact hparse
  · rw [BT6,eval_subst_std,hb];exact bCarrier_exact hparse
  · rw [NT6,eval_subst_std,hn];exact nCarrier_exact hF

theorem replyActual_clock (l:Lead)(c:Challenge)(r:Reply)(v:Bool)(h:actualTerminal l c r v)
    (hc:Eval stdCanonical (clockNums stdCanonical r.N.size r.T.size l.D.size)
       (fun _=>stdStr r.K) PaperI.NativeFormula.clockFormula):
    Eval stdCanonical (clockNums stdCanonical r.N.size r.T.size l.D.size)
       (fun _=>stdStr (replyActual l c r.Z r.a).K) PaperI.NativeFormula.clockFormula:=by
  let x:=sixEnv l.E l.D c.F c.w r.Z r.a
  obtain ⟨ht,hq,hb,hn⟩:=replyActual_fields l c r v h
  change (evalTerm TT6 x).size=r.T.size at ht
  change (evalTerm NT6 x).size=r.N.size at hn
  have hbase:(evalTerm BClock6 x).size=r.N.size+2:=by
    change (evalCode clockAdd (fun j=>evalTerm (![NT6,two] j) x)).size=_
    rw [eval_vec2,clockAdd_exact,hn]
    change r.N.size+Nat.size 2=r.N.size+2
    have hh:Nat.size (2:Nat)=2:=by
      change Nat.size (Nat.bit false 1)=2
      rw [Nat.size_bit (by decide),Nat.size_one]
    rw [hh]
  let y:=fun j=>evalTerm (![BClock6,TT6,.var 4] j) x
  have hy1:(y 0).size=r.N.size+2:=hbase
  have hy2:(y 1).size=r.T.size:=ht
  have hy3:(y 2).size=l.D.size:=rfl
  change Eval stdCanonical _ (fun _=>stdStr (evalTerm KT6 x)) _
  rw [KT6,eval_subst_std]
  exact formed_clock_replace y r.N.size r.T.size l.D.size hy1 hy2 hy3
    (terminal_positive_time l c r v h) _ hc

theorem replyActual_valid (l:Lead)(c:Challenge)(r:Reply)(h:realReply l c r):
    realReply l c (replyActual l c r.Z r.a):=by
  unfold realReply at h
  have hdec:=(signedMatrix_exact stdCanonical l.D.size r.T.size r.Q.size r.B.size r.N.size
    (stdStr l.E) (stdStr c.F) (stdStr c.w) (stdStr r.Z) (stdStr r.K) (stdStr r.a)
    (fun _=>l.D.size) (fun _=>stdStr l.E)).mp h
  rcases hdec with ⟨hclk,⟨hy,hv⟩|⟨hn,hv⟩⟩
  · obtain ⟨ht,hq,hb,hn⟩:=replyActual_fields l c r true hy
    unfold realReply
    rw [ht,hq,hb,hn]
    apply (signedMatrix_exact stdCanonical l.D.size r.T.size r.Q.size r.B.size r.N.size
      (stdStr l.E) (stdStr c.F) (stdStr c.w) (stdStr r.Z)
      (stdStr (replyActual l c r.Z r.a).K) (stdStr r.a)
      (fun _=>l.D.size) (fun _=>stdStr l.E)).mpr
    exact ⟨replyActual_clock l c r true hy hclk,Or.inl ⟨hy,hv⟩⟩
  · obtain ⟨ht,hq,hb,hn'⟩:=replyActual_fields l c r false hn
    unfold realReply
    rw [ht,hq,hb,hn']
    apply (signedMatrix_exact stdCanonical l.D.size r.T.size r.Q.size r.B.size r.N.size
      (stdStr l.E) (stdStr c.F) (stdStr c.w) (stdStr r.Z)
      (stdStr (replyActual l c r.Z r.a).K) (stdStr r.a)
      (fun _=>l.D.size) (fun _=>stdStr l.E)).mpr
    exact ⟨replyActual_clock l c r false hn hclk,Or.inr ⟨hn,hv⟩⟩


#print axioms replyTerms_exact
#print axioms replyActual_fields
#print axioms replyActual_clock
#print axioms replyActual_valid
end
end G3510
