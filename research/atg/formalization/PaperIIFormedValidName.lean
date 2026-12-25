import PaperIIFormedTerminalNames
import GrammarVPVFormedWidth
import GrammarVPVFormedRow
/-! Concrete formed validity predicate for the actual 972-row native
decision table, without requiring a supplied rank word: the already
verified formed saturated binary field reader checks each destination,
and the formed width computes exact ordinary binary width. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
namespace ATG.PaperII.FormedValidName
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATG.TwoSorted
open ATG.PaperII.OldBoundedCompiler ATG.PaperII.TypedNativeTotal
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormedPower ATG.GrammarVPVBoundedCompiler
open ATG.GrammarVPVFormedField ATG.GrammarVPVFormedWidth ATG.GrammarVPVFormedRow
noncomputable section
abbrev Bits := PaperI.Native.Bits
abbrev Str := Car .str

def shapeFormula : Formula :=
  let q:=free 0
  let b:=free 1
  let stride:=add b (numeral 22)
  let count:=mul q (numeral 972)
  let off:=succ q
  let area:=add off (mul count stride)
  (PaperI.NativeFormula.and (le one q)
    (PaperI.NativeFormula.and (eq (len 0) (succ area)) (PaperI.NativeFormula.and (bit area 0)
      (PaperI.NativeFormula.and (all q fun j=>imp (lt j q) (bit j 0))
        (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit q 0))
          (all count fun r=>imp (lt r count)
              (all (numeral 11) fun j=>imp (lt j (numeral 11))
                (let a:=add off (add (mul r stride) (add b (mul (numeral 2) j)))
                 PaperI.NativeFormula.not (PaperI.NativeFormula.and (bit a 0) (bit (succ a) 0)))))))))) 0

def Shape (q b : Nat) (E : Bits) : Prop :=
  0<q ∧ E.length=q+1+q*972*(b+22)+1 ∧ bitAt E (q+1+q*972*(b+22)) ∧
  (∀ j<q,bitAt E j) ∧ ¬bitAt E q ∧
  (∀ r<q*972,∀ j<11,¬(bitAt E (q+1+(r*(b+22)+(b+2*j))) ∧
      bitAt E (q+1+(r*(b+22)+(b+2*j))+1)))

theorem shape_exact (q b : Nat) (E : Bits) :
    Eval listModel (bodyEnv q b) (fun _=>E) shapeFormula ↔ Shape q b E := by
  simp [shapeFormula,Shape,bodyEnv,listModel,bitAt,Eval,evalTerm,push,
    all,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,add,mul,one,succ,
    numeral,eval_natTerm_expanded,Nat.lt_iff_le_and_ne,and_imp,Nat.add_assoc]
  omega

theorem value_eq (w : Bits) : ATG.GrammarRecords.value w=beValue w := by
  induction w with
  | nil=>rfl
  | cons a r ih=>cases a <;> simp [ATG.GrammarRecords.value,beValue,bitNat,ih]

def dest (q b : Nat) (E : Bits) (r : Nat) :=
  beValue ((E.drop (q+1+r*(b+22))).take b)

theorem rank_prefix_word (q : Nat) :
    rankPrefix q (PaperI.Native.width q) (rankWord q (PaperI.Native.width q) (rankRows q))=some (rankRows q) := by
  have hg:=rankWord_good (rankRows_ok q)
  have hl: (rankWord q (PaperI.Native.width q) (rankRows q)).length=(q+2)*PaperI.Native.width q:=by
    unfold rankWord
    rw [(listCodec _ _).encode_size _ hg,listCodec_size]
    rfl
  unfold rankPrefix
  rw [←hl,List.take_length]
  exact ((listCodec _ _).exact_decode _ _).mpr ⟨hg,rfl⟩

theorem destination_rank (q : Nat) (E : Bits) (r : Nat) (h:Shape q (PaperI.Native.width q) E)
    (hr:r<q*972) :
    (∃ z≤q+1,∀ j<PaperI.Native.width q,bitAt E (q+1+(r*(PaperI.Native.width q+22)+j)) ↔
        bitAt (rankWord q (PaperI.Native.width q) (rankRows q)) (z*PaperI.Native.width q+j)) ↔
      dest q (PaperI.Native.width q) E r≤q+1 := by
  let b:=PaperI.Native.width q
  let o:=q+1+r*(b+22)
  let l:=(E.drop o).take b
  have ht:o+b≤E.length:=by
    have he:=h.2.1
    have hmul:=Nat.mul_le_mul_right (b+22) (show r+1≤q*972 by omega)
    rw [Nat.add_mul,Nat.one_mul] at hmul
    dsimp [o,b] at *
    omega
  have hl:l.length=b:=by
    dsimp [l]
    exact slice_length ht
  have hR:=rankRows_ok q
  have hrow (z : Nat) (hz:z≤q+1): (rankRows q).getD z [] = beBits b z:=by
    simp [rankRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega:z<q+2),b]
  constructor
  · rintro ⟨z,hz,hbits⟩
    have he:l=(rankRows q).getD z []:=by
      apply bits_eq_of_getD (by rw [hl,(hR.2.1 z (by omega)).1])
      intro j hj
      have hj':j<b:=by omega
      have hh:=hbits j hj'
      unfold bitAt at hh
      rw [rankWord_bit hR hz hj'] at hh
      have hslice:=slice_bit E o b j hj'
      have ho:q+1+(r*(b+22)+j)=o+j:=by simp [o,Nat.add_assoc]
      rw [ho,←hslice] at hh
      have hEq : ∀ a b : Bool,(a=true↔b=true)→a=b := by decide
      exact hEq _ _ hh
    have hv:= (hR.2.1 z (by omega)).2
    change beValue l≤q+1
    rw [he,hv]
    exact hz
  · intro hdest
    let z:=beValue l
    have hz:z≤q+1:=hdest
    have he:l=(rankRows q).getD z []:=by
      apply beValue_injective (by rw [hl,(hR.2.1 z (by omega)).1])
      exact (hR.2.1 z (by omega)).2.symm
    refine ⟨z,hz,?_⟩
    intro j hj
    unfold bitAt
    rw [rankWord_bit hR hz hj,←he]
    have hs:=slice_bit E o b j hj
    change l.getD j false=E.getD (o+j) false at hs
    rw [hs]
    dsimp [o,b]
    simp only [Nat.add_assoc]

theorem local_parse (q : Nat) (E : Bits) :
    (Shape q (PaperI.Native.width q) E ∧ ∀ r<q*972,dest q (PaperI.Native.width q) E r≤q+1) ↔
      ∃ A,parseMarked .decision E=some A ∧ A.q=q := by
  rw [←fullCodeFormula_parser (rank_prefix_word q) (rankRows_ok q),fullCodeFormula_semantics]
  constructor
  · rintro ⟨h,hd⟩
    obtain ⟨hq,hlen,hm,hpre,hzero,ha⟩:=h
    exact ⟨hq,hlen,hm,hpre,hzero,fun r hr=>(destination_rank q E r ⟨hq,hlen,hm,hpre,hzero,ha⟩ hr).mpr (hd r hr),ha⟩
  · rintro ⟨hq,hlen,hm,hpre,hzero,hd,ha⟩
    have h:Shape q (PaperI.Native.width q) E:=⟨hq,hlen,hm,hpre,hzero,ha⟩
    exact ⟨h,fun r hr=>(destination_rank q E r h hr).mp (hd r hr)⟩

abbrev V0 : Fin 1→Ty := fun _=>.str
abbrev VD := prepend V0
abbrev VQ := prepend VD
abbrev VB := prepend VQ
abbrev VR := prepend VB

def shapeBinding : Binding VB where
  num i:=.sizeVar (if i=0 then 1 else 0)
  str _:=3
  strType _:=rfl

def widthGood : BFormula VB := .atom (.equal (.var 0) (.app widthCode (fun _=>cplus (.var 1) oT)))
def destGood : BFormula VB :=
  BFormula.all (.mul (.sizeVar 1) (Nat.rec Base.zero (fun _ b=>.add b .one) 972))
    (.atom (clt (fieldT (.var 1)
      (cplus (cplus (.var 2) oT) (cmul (.var 0) (cplus (.var 1) (Nat.rec zT (fun _ b=>cplus b oT) 22))))
      (cplus (.var 2) (cplus oT oT)) (.var 4)) (cplus (.var 2) (cplus oT oT))))

def validBody : BFormula VD :=
  .ex (.add (.sizeVar 1) .one) (.ex (.add (.sizeVar 2) .one)
    (.and (translate shapeBinding shapeFormula) (.and widthGood destGood)))
def formedValid : Code 1 V0 .num := decision (compile validBody)

theorem valid_shape_eval (E : Str) (q b : Nat) :
    bsat (extend b (extend q (extend 0 ![E]))) (translate shapeBinding shapeFormula) ↔ Shape q b E.val := by
  rw [translate_exact]
  have hn:oldNum shapeBinding (extend b (extend q (extend 0 ![E])))=bodyEnv q b:=by
    funext j
    by_cases h:j=0 <;> simp [oldNum,shapeBinding,bodyEnv,h] <;> rfl
  have hs:oldStr shapeBinding (extend b (extend q (extend 0 ![E])))=(fun _=>E.val):=rfl
  rw [hn,hs]
  exact shape_exact q b E.val

theorem valid_width_eval (E : Str) (q b : Nat) (hq:0<q) :
    bsat (extend b (extend q (extend 0 ![E]))) widthGood ↔ b=PaperI.Native.width q := by
  change b=(realizeCode widthCode).run (fun _=>q+1) ↔ _
  have he:(fun _ : Fin 1=>q+1)=(![q+1]:Fin 1→Nat):=by funext j; fin_cases j; rfl
  rw [he,widthCode_correct (q+1) (by omega)]
  rfl

theorem valid_dest_eval (E : Str) (q b : Nat) (h:Shape q b E.val) :
    bsat (extend b (extend q (extend 0 ![E]))) destGood ↔ ∀ r<q*972,dest q b E.val r≤q+1 := by
  rw [destGood,bsat_all]
  -- fixed numeral and the formed unary field operations
  change (∀ r<q*972,_) ↔ _
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro hr
  simp only [bsat,sat_lt,fieldT_value]
  change (read (q+1+r*(b+22)) (q+2) E b).val.length<q+2 ↔ _
  have ht:q+1+r*(b+22)+b≤E.val.length:=by
    have he:=h.2.1
    have hm:=Nat.mul_le_mul_right (b+22) (show r+1≤q*972 by omega)
    rw [Nat.add_mul,Nat.one_mul] at hm
    omega
  rw [read_overflow_iff _ _ _ _ ht]
  unfold dest ATG.GrammarField.pval
  rw [value_eq]
  omega

theorem formed_valid_exact (E : Str) : (realizeCode formedValid).run ![E]=1 ↔ valid E := by
  rw [formedValid,decision_one,compile_correct]
  simp only [validBody,bsat,Base.op,badd,bvar,bconst]
  change (∃ q<E.val.length+1,∃ b<E.val.length+1,_) ↔ _
  simp only [Nat.lt_succ_iff]
  constructor
  · rintro ⟨q,hq,b,hb,hs,hw,hd⟩
    have hs' := (valid_shape_eval E q b).mp hs
    have he: b=PaperI.Native.width q:=(valid_width_eval E q b hs'.1).mp hw
    subst b
    obtain ⟨A,hA,_⟩:=(local_parse q E.val).mp ⟨hs',(valid_dest_eval E q _ hs').mp hd⟩
    exact ⟨A,hA⟩
  · rintro ⟨A,hA⟩
    have hlen:=parseMarked_length hA
    obtain ⟨hs,hd⟩:=(local_parse A.q E.val).mpr ⟨A,hA,rfl⟩
    refine ⟨A.q,by omega,PaperI.Native.width A.q,?_,(valid_shape_eval E A.q _).mpr hs,
      (valid_width_eval E A.q _ hs.1).mpr rfl,(valid_dest_eval E A.q _ hs).mpr hd⟩
    have hlog:=Nat.log2_le_self (A.q+1)
    unfold PaperI.Native.width
    omega

#print axioms shape_exact
#print axioms value_eq
#print axioms rank_prefix_word
#print axioms destination_rank
#print axioms local_parse
#print axioms valid_shape_eval
#print axioms valid_width_eval
#print axioms valid_dest_eval
#print axioms formed_valid_exact
end
end ATG.PaperII.FormedValidName
