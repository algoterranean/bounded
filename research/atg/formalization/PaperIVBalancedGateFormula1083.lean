import PaperIVBalancedGateSem1083
import PaperIVBalancedGatePinBridge1083

/-! A literal bounded-language gate witness checker on the actual four
descriptor strings and a fifth assignment string. This closes the
semantic-to-syntax interface at the source of the geometric compiler. -/
namespace ATG.PaperIVBalanced1083
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def tripleP (r k a b c : E) : P := and (table r k a 0) (and (table r k b 1) (table r k c 2))
def gateP (k a b c : E) : P :=
  and (imp (bit k 3) (iff (bit c 4) (and (bit a 4) (bit b 4))))
      (imp (PaperI.NativeFormula.not (bit k 3)) (iff (bit c 4) (xorP (bit a 4) (bit b 4))))

def gateWFFormula : Formula :=
  let r:=free 0
  let m:=free 1
  (all m fun k=>imp (lt k m) (existsN r fun a=>existsN r fun b=>existsN r fun c=>
    and (tripleP r k a b c)
      (all r fun i=>all r fun j=>all r fun l=>
        imp (tripleP r k i j l) (and (eq i a) (and (eq j b) (eq l c)))))) 0

def gateWitnessFormula : Formula :=
  let r:=free 0
  let m:=free 1
  (and (le (len 4) (succ (dim r))) (and (bit (dim r) 4) (and (bit zero 4)
      (all m fun k=>imp (lt k m) (all r fun a=>all r fun b=>all r fun c=>
        imp (tripleP r k a b c) (gateP k a b c)))))) 0

def gateOnly : FullFormula :=
  .someS (.bounded (subBound NTerm.var (fun i=>if i=4 then 0 else i+1) gateWitnessFormula))

def gateEnv {M:Model} (s:SEnv M) (W:M.Str) : SEnv M := fun j=>if j=4 then W else s j

theorem gateWF_semantics (M : Model) (n:NEnv M) (s:SEnv M) :
    Eval M n s gateWFFormula ↔ GateWF M (n 0) (n 1) s := by
  simp [gateWFFormula,GateWF,tripleP,Triple,table,tableM,index,indexM,dim,strict,all,existsN,free,
    bit,eq,le,lt,imp,PaperI.NativeFormula.and,add,mul,one,succ,Eval,evalTerm,push,evalNatTerm_generic,suc,←and_assoc]
  constructor
  · intro h k hk hn
    obtain ⟨a,ha,b,hb,c,⟨⟨⟨hc,hA⟩,hB⟩,hC⟩,hu⟩:=h k hk hn
    exact ⟨a,b,c,⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hA⟩,hB⟩,hC⟩,fun i j l hi hj hl hA' hB' hC'=>hu i hi j hj l hl hA' hB' hC'⟩
  · intro h k hk hn
    obtain ⟨a,b,c,⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hA⟩,hB⟩,hC⟩,hu⟩:=h k hk hn
    exact ⟨a,ha,b,hb,c,⟨⟨⟨hc,hA⟩,hB⟩,hC⟩,fun i hi j hj l hl hA' hB' hC'=>hu i j l hi hj hl hA' hB' hC'⟩

theorem gateWitness_semantics (M : Model) (n:NEnv M) (s:SEnv M) (W:M.Str) :
    Eval M n (gateEnv s W) gateWitnessFormula ↔ GateWitness M (n 0) (n 1) s W := by
  simp only [gateWitnessFormula,GateWitness,VLayout,gateP,GateSem,tripleP,Triple,table,tableM,index,indexM,
    dim,strict,all,free,bit,le,lt,imp,iff,xorP,Xor,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,add,mul,one,zero,succ,len,Eval,evalTerm,push,evalNatTerm_generic,suc,
    gateEnv,show ¬(0:Nat)=4 by decide,show ¬(1:Nat)=4 by decide,show ¬(2:Nat)=4 by decide,
    show ¬(3:Nat)=4 by decide,if_false,if_true]
  constructor
  · rintro ⟨hl,hm,hz,h⟩
    refine ⟨⟨hl,hm,hz⟩,?_⟩
    intro k hk a b c ha hb hc ht
    have h' := h k hk.1 hk a ha b hb c hc ht
    by_cases hh:M.bit k (s 3)
    · exact (if_pos hh).mpr ⟨(h'.1 hh).1,(h'.1 hh).2⟩
    · exact (if_neg hh).mpr ⟨(h'.2 hh).1,(h'.2 hh).2⟩
  · rintro ⟨⟨hl,hm,hz⟩,h⟩
    refine ⟨hl,hm,hz,?_⟩
    intro k hk hks a ha b hb c hc ht
    have h' := h k hks a b c ha hb hc ht
    constructor
    · intro hh; rw [if_pos hh] at h'; exact ⟨h'.mp,h'.mpr⟩
    · intro hh; rw [if_neg hh] at h'; exact ⟨h'.mp,h'.mpr⟩

theorem gateOnly_semantics (M:Model) (n:NEnv M) (s:SEnv M) :
    Holds M n s gateOnly ↔ ∃ W,GateWitness M (n 0) (n 1) s W := by
  have henv (W:M.Str) : subSEnv M (push W s) (fun i=>if i=4 then 0 else i+1)=gateEnv s W := by
    funext j
    by_cases h:j=4 <;> simp [gateEnv,subSEnv,push,h]
  constructor
  · rintro ⟨W,hW⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=4 then 0 else i+1) gateWitnessFormula) at hW
    rw [eval_subBound,henv] at hW
    exact ⟨W,(gateWitness_semantics M n s W).mp hW⟩
  · rintro ⟨W,hW⟩
    refine ⟨W,?_⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=4 then 0 else i+1) gateWitnessFormula)
    rw [eval_subBound,henv]
    exact (gateWitness_semantics M n s W).mpr hW
def pinnedSpec : Formula := .and gateWitnessFormula
  ((and (PaperI.NativeFormula.not (bit (free 2) 4)) (bit (free 3) 4)) 0)
def pinnedOnly : FullFormula := .someS (.bounded (subBound NTerm.var (fun i=>if i=4 then 0 else i+1) pinnedSpec))

theorem pinnedOnly_semantics (M:Model) (n:NEnv M) (s:SEnv M) :
    Holds M n s pinnedOnly ↔ ∃ W,Pinned M (n 0) (n 1) (n 2) (n 3) s W := by
  have henv (W:M.Str) : subSEnv M (push W s) (fun i=>if i=4 then 0 else i+1)=gateEnv s W := by
    funext j
    by_cases h:j=4 <;> simp [gateEnv,subSEnv,push,h]
  have hsem (W:M.Str) : Eval M n (gateEnv s W) pinnedSpec ↔
      Pinned M (n 0) (n 1) (n 2) (n 3) s W := by
    change (_ ∧ _) ↔ _
    rw [gateWitness_semantics]
    simp [Pinned,free,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.not,Eval,evalTerm,gateEnv]
  constructor
  · rintro ⟨W,hW⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=4 then 0 else i+1) pinnedSpec) at hW
    rw [eval_subBound,henv] at hW
    exact ⟨W,(hsem W).mp hW⟩
  · rintro ⟨W,hW⟩
    refine ⟨W,?_⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=4 then 0 else i+1) pinnedSpec)
    rw [eval_subBound,henv]
    exact (hsem W).mpr hW

theorem literal_pinned_sparse_reduction (M : Model) (HV : Satisfies M V0.Axiom) (n:NEnv M) (s:SEnv M)
    (hz:M.le (n 2) (n 0)) (ht:M.le (n 3) (n 0)) (hWF : Eval M n s gateWFFormula) :
    ∃ q I rp O,PinnedSource M (n 0) (n 1) (n 2) (n 3) s q ∧ GateWord M (n 0) (pinRows M (n 1)) q I ∧
      suc M rp=rectAreaM M (n 0) (pinRows M (n 1)) ∧ EmittedWord M (n 0) (pinRows M (n 1)) I O ∧
      Eval M (numEnv rp (outRowsM M (n 0) (pinRows M (n 1)))) (strEnv O O) sparseInput ∧
      (Holds M (numEnv rp (outRowsM M (n 0) (pinRows M (n 1)))) (fun _=>O) sparseRankOnly ↔
        Holds M n s pinnedOnly) := by
  obtain ⟨q,I,rp,O,hq,hI,hD,hE,hs,he⟩:=pinned_sparse_reduction M HV (n 0) (n 1) (n 2) (n 3) s hz ht
    ((gateWF_semantics M n s).mp hWF)
  exact ⟨q,I,rp,O,hq,hI,hD,hE,hs,he.trans (pinnedOnly_semantics M n s).symm⟩

end
end ATG.PaperIVBalanced1083
