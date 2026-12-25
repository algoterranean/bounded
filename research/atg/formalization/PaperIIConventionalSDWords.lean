import PaperIIPCMStreaming
import PaperINativeSATToken
import PNP.Complexity.ForwardNP.Foundations

/-! Actual deterministic native streaming decoder for the conventional
NP verifier's self-delimiting doubled-bit format. Separate prefix and
suffix projections are genuine fixed clocked native programs. Behavior
on malformed words is total; exactness on all canonical encodeSD inputs
is proved without assuming a parse or verifier transfer. -/
set_option maxHeartbeats 450000
namespace ATG.PaperII.ConventionalSDWords
open PaperI.Native Loader PCMKernelClosure PCMStreaming PCMEnum PCMClocked
open PCMIdentity (cfg)
open PCMCutoff (iter iter_add)
open PNP.Complexity

def next (s:Nat)(b:Bool):Nat:=
  if s=0 then (if b then 2 else 1)
  else if s=3 then 3
  else if (s=1∧b=false)∨(s=2∧b=true) then 0 else 3

def emit (suffix:Bool)(s:Nat)(b:Bool):Word:=
  if suffix then (if s=3 then [b] else [])
  else if (s=1∧b=false)∨(s=2∧b=true) then [b] else []

def bits (suffix:Bool)(s:Nat):Word→Word
  | []=>[]
  | b::w=>emit suffix s b++bits suffix (next s b) w

def spec (suffix:Bool):PCMStreaming.Spec where
  q:=4
  action s a:=if a=0 then ⟨s,2,0⟩ else if a=3 then ⟨4,1,2⟩
    else ⟨next s (a=2),2,if (emit suffix s (a=2)).isEmpty then 0 else a⟩
  pos:=by decide
  legal:=by
    intro s a hs ha
    have hS:s=0∨s=1∨s=2∨s=3:=by omega
    have hA:a=0∨a=1∨a=2∨a=3:=by omega
    rcases hS with h|h|h|h <;> rcases hA with e|e|e|e <;> rw [h,e] <;> cases suffix <;> decide

theorem next_bound (s:Nat)(b:Bool):next s b<4:=by
  unfold next
  split
  · split <;> decide
  · split
    · decide
    · split <;> decide

theorem start (suffix:Bool)(F:Word)(T:Nat):
    step .search (some (code (spec suffix))) F (cfg T 0 0 [])=cfg T 0 1 []:=by
  rw [step_live _ _ _ _ _ _ (by change 0<4;decide)]
  simp [spec,inputSymbol,moveInput,moveHead,appendAction]

theorem stepData (suffix:Bool)(s:Nat)(b:Bool)(pre tail:Word)(T:Nat)(out:Word)(hs:s<4):
    step .search (some (code (spec suffix))) (pre++b::tail)
      (cfg T s (pre.length+1) out)=
      cfg T (next s b) (pre.length+2) (out++emit suffix s b):=by
  rw [step_live _ _ _ _ _ _ hs,PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++b::tail).length+1:=by simp
  have hS:s=0∨s=1∨s=2∨s=3:=by omega
  rcases hS with h|h|h|h <;> subst s <;> cases suffix <;> cases b <;>
    simp [spec,next,emit,bitNat,moveInput,moveHead,Nat.min_eq_right hh,appendAction]

theorem scan (suffix:Bool)(s:Nat)(pre w:Word)(T:Nat)(out:Word)(hs:s<4):
    iter (step .search (some (code (spec suffix))) (pre++w)) (cfg T s (pre.length+1) out) (w.length+1)=
      cfg T 4 ((pre++w).length+1) (out++mark (bits suffix s w)):=by
  induction w generalizing pre s out with
  | nil=>
    simp only [List.append_nil,List.length_nil,Nat.zero_add]
    change step .search (some (code (spec suffix))) pre (cfg T s (pre.length+1) out)=_
    rw [step_live _ _ _ _ _ _ hs]
    simp [spec,inputSymbol,appendAction,moveInput,moveHead,bits,mark]
  | cons b w ih=>
    rw [show (b::w).length+1=1+(w.length+1) by simp;omega,iter_add]
    change iter _ (step .search (some (code (spec suffix))) (pre++b::w) (cfg T s (pre.length+1) out)) (w.length+1)=_
    rw [stepData _ _ _ _ _ _ _ hs]
    have h:=ih (next s b) (pre++[b]) (out++emit suffix s b) (next_bound s b)
    rw [show pre++[b]++w=pre++b::w by simp,
      show (pre++[b]).length+1=pre.length+2 by simp] at h
    rw [h]
    simp [bits,mark,List.append_assoc]

theorem bits_rep (suffix:Bool):WRep (bits suffix 0):=by
  refine ⟨routine (spec suffix) 0,?_⟩
  intro F
  have hS:=start suffix F (F.length+2)
  have hRun:=scan suffix 0 [] F (F.length+2) [] (by decide)
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at hRun
  apply routine_correct _ _ _ _ (F.length+2) (F.length+1) (by simp)
  rw [show F.length+2=1+(F.length+1) by omega,iter_add]
  simp only [Nat.pow_one,Nat.zero_add,show 1+(F.length+1)=F.length+2 by omega]
  change iter _ (step .search (some (code (spec suffix))) F (cfg (F.length+2) 0 0 [])) (F.length+1)=_
  rw [hS,hRun]
  rfl

theorem suffix_bits (suffix:Bool)(cert:Word):bits suffix 3 cert=(if suffix then cert else []):=by
  induction cert with
  | nil=>cases suffix <;> rfl
  | cons b rest ih=>cases suffix <;> cases b <;> simp [bits,emit,next,ih]

theorem encode_bits (suffix:Bool)(F a:Word):
    bits suffix 0 (encodeSD F a)=(if suffix then a else F):=by
  induction F with
  | nil =>
    change bits suffix 0 (false::true::a)=_
    cases suffix <;> simp [bits,emit,next,suffix_bits]
  | cons b F ih=>
    change bits suffix 0 (b::b::encodeSD F a)=_
    cases suffix <;> cases b <;> simp [bits,emit,next,ih]

#print axioms next_bound
#print axioms stepData
#print axioms scan
#print axioms bits_rep
#print axioms suffix_bits
#print axioms encode_bits
end ATG.PaperII.ConventionalSDWords
