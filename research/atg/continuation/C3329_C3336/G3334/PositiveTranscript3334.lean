import Std
namespace G3334

inductive Action (Q:Type)
| stop (b:Bool)
| ask (q:Q)

variable {S Q W : Type}
variable (act:S→Action Q)(next:S→W→S)(val:Q→W→Prop)

-- Complete cap-free transcript: no test of a failed or late query.
-- Acceptance uses only the actual positive witness relation at each call.
inductive Replay : S→List W→Bool→Prop
| done {s b} : act s=.stop b → Replay s [] b
| ask {s q w ws b} : act s=.ask q → val q w →
    Replay (next s w) ws b → Replay s (w::ws) b

variable {act next val}

theorem replayStep {s:S}{q:Q}{w:W}{ws:List W}{b:Bool}
    (hs:act s=.ask q)(h:Replay act next val s (w::ws) b):
    val q w ∧ Replay act next val (next s w) ws b:=by
  cases h with
  | ask ht hv hr =>
    have he:=Action.ask.inj (hs.symm.trans ht)
    subst q
    exact ⟨hv,hr⟩

-- A bounded promise-preserving controller. The universal branch
-- condition says any verified witness can be used, not a chosen oracle.
inductive Ready (act:S→Action Q)(next:S→W→S)(val:Q→W→Prop) : Nat→S→Prop
| stop {k s b} : act s=.stop b → Ready act next val k s
| ask {k s q} : act s=.ask q → (∃w,val q w) →
    (∀w,val q w→Ready act next val k (next s w)) →
    Ready act next val (k+1) s

theorem readyComplete {s:S}{k:Nat}(h:Ready act next val k s):
    ∃ws b,Replay act next val s ws b ∧ ws.length≤k:=by
  induction h with
  | stop hs=>exact ⟨[],_,Replay.done hs,by simp⟩
  | ask hs hv hh ih=>
    obtain ⟨w,hw⟩:=hv
    obtain ⟨ws,b,hr,hlen⟩:=ih w hw
    exact ⟨w::ws,b,Replay.ask hs hw hr,by simp only [List.length_cons];omega⟩

-- Every negative input gets a short *positive-only* transcript if the
-- controller is uniformly sound and all its promise queries complete.
theorem negativeCertificate {I:Type}(init:I→S)(sat:I→Prop)(budget:I→Nat)
    (ready:∀x,Ready act next val (budget x) (init x))
    (sound:∀x ws b,Replay act next val (init x) ws b→(b=true↔sat x))
    (x:I):
    (¬sat x)↔∃ws,ws.length≤budget x∧Replay act next val (init x) ws false:=by
  constructor
  · intro hn
    obtain ⟨ws,b,hr,hl⟩:=readyComplete (ready x)
    cases b
    · exact ⟨ws,hl,hr⟩
    · exact False.elim (hn ((sound x ws true hr).mp rfl))
  · rintro ⟨ws,_,hr⟩ hx
    have hh: false=true:=(sound x ws false hr).mpr hx
    contradiction

-- Even weaker, only NO-transcript soundness/completeness is needed.
-- Thus no promise about calls on positive inputs is essential.
theorem weakNegativeCertificate {I:Type}(init:I→S)(sat:I→Prop)(budget:I→Nat)
    (noSound:∀x ws,Replay act next val (init x) ws false→¬sat x)
    (noComplete:∀x,¬sat x→∃ws,ws.length≤budget x∧Replay act next val (init x) ws false)
    (x:I):
    ¬sat x↔∃ws,ws.length≤budget x∧Replay act next val (init x) ws false:=by
  exact ⟨noComplete x,fun ⟨ws,_,hr⟩=>noSound x ws hr⟩

-- Paid size includes one unit/framing cost per witness. A bounded
-- number of polynomial-size witnesses has polynomial-size transcript.
def size (f:W→Nat) : List W→Nat
  | []=>0
  | w::ws=>f w+1+size f ws

theorem sizeBound(f:W→Nat)(ws:List W)(B:Nat)(h:∀w∈ws,f w≤B):
    size f ws ≤ ws.length*(B+1):=by
  induction ws with
  | nil=>simp [size]
  | cons w ws ih=>
    have hw:=h w (by simp)
    have ht:∀v∈ws,f v≤B:=fun v hv=>h v (List.mem_cons_of_mem _ hv)
    simp only [size,List.length_cons,Nat.add_mul,Nat.one_mul]
    have hi:=ih ht
    omega

-- Converse relation: if there is a sound complete NP verifier on
-- each polarity, one tagged disjunction is a guaranteed positive query.
def Tagged {I A B:Type}(V:I→A→Prop)(R:I→B→Prop)(x:I) : Sum A B→Prop
  | .inl w=>V x w
  | .inr z=>R x z

def verdict {A B:Type}:Sum A B→Bool
  | .inl _=>true
  | .inr _=>false

theorem taggedTotal {I A B:Type}(V:I→A→Prop)(R:I→B→Prop)(sat:I→Prop)
    (vcomplete:∀x,sat x→∃w,V x w)
    (rcomplete:∀x,¬sat x→∃z,R x z)(x:I):
    ∃u,Tagged V R x u:=by
  classical
  by_cases h:sat x
  · obtain ⟨w,hw⟩:=vcomplete x h
    exact ⟨.inl w,hw⟩
  · obtain ⟨z,hz⟩:=rcomplete x h
    exact ⟨.inr z,hz⟩

theorem taggedSound {I A B:Type}(V:I→A→Prop)(R:I→B→Prop)(sat:I→Prop)
    (vsound:∀x w,V x w→sat x)
    (rsound:∀x z,R x z→¬sat x)(x:I)(u:Sum A B)(hu:Tagged V R x u):
    verdict u=true↔sat x:=by
  cases u with
  | inl w=>exact ⟨fun _=>vsound x w hu,fun _=>rfl⟩
  | inr z=>exact ⟨fun h=>by contradiction,fun h=>False.elim (rsound x z hu h)⟩

-- Fixed canonical output agreement alone does not yield local
-- transcript soundness: both answers valid, only one selected.
theorem canonicalCounter :
    let val : Unit→Bool→Prop := fun _ _=>True
    let act : Option Bool→Action Unit :=
      fun s=>match s with | none=>.ask () | some b=>.stop b
    let next : Option Bool→Bool→Option Bool := fun _ b=>some b
    Replay act next val none [true] true ∧
    Replay act next val none [false] false := by
  exact ⟨Replay.ask rfl trivial (Replay.done rfl),
    Replay.ask rfl trivial (Replay.done rfl)⟩

#print axioms replayStep
#print axioms readyComplete
#print axioms negativeCertificate
#print axioms weakNegativeCertificate
#print axioms sizeBound
#print axioms taggedTotal
#print axioms taggedSound
#print axioms canonicalCounter
end G3334
