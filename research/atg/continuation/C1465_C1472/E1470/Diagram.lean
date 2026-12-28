import FirstTerminalNative
import PaperII
/-! Finite Skolem diagrams using the ORIGINAL packed native decision trace,
packed capped clock, and marked raw SAT verifier. No native serializer
or generic object-theory compiler is asserted. -/
namespace ATG.PaperII.FiniteDiagram1470
set_option linter.unusedSimpArgs false
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)

structure Reply where
  ticks : Nat
  packed : Bits
  clock : Bits
  assignment : Bits
  deriving DecidableEq, Inhabited

def raw (F:Bits):Bits:=(unmark F).getD []

def configs (H:Code) (F:Bits) (t:Nat):List Config:=
  makeChain (step .decision (some H) (raw F)) (initial .decision (some H) t) t

def packed (H:Code) (F:Bits) (t:Nat):Bits:=
  packTrace .decision H.q (raw F).length t (rankRows H.q)
    ((configs H F t).map (encodeWire .decision H.q (raw F).length t))

def clock (F:Bits) (d t:Nat):Bits:=
  packClock t d ((List.range (d+1)).map (fun i=>oneHot (t+1) (PaperI.capped ((raw F).length+2) t i)))

def choose (H:Code) (F:Bits) (d t:Nat) (assignment:Bits):Reply:=⟨t,packed H F t,clock F d t,assignment⟩

def v (F a:Bits):Bool:=ATG.PaperII.RawParser.verify F a

def endpoint (H:Code) (F:Bits) (t:Nat):Nat:=
  (iterate (step .decision (some H) (raw F)) (initial .decision (some H) t) t).state

/-- Canonical physical-record lane. Recompute only at the supplied unary
trace horizon; no exponent-sized simulation. Packed trace and clock must
be the literal original checked words. -/
def R (E:Bits) (d:Nat) (F:Bits) (r:Reply):Bool:=
  match parseMarked .decision E with
  | none=>false
  | some H=>
      if d=0 then false else
      match unmark F with
      | none=>true
      | some _=>
          decide (0<r.ticks) &&
          decide (r.ticks≤r.packed.length) &&
          decide (d≤r.clock.length) &&
          decide (r.packed=packed H F r.ticks) &&
          checkPackedTrace .decision E F r.ticks r.packed &&
          checkPackedClock ((raw F).length+2) r.ticks d r.clock &&
          (firstTerminal (step .decision (some H) (raw F)) H.q (initial .decision (some H) r.ticks) r.ticks == some r.ticks) &&
          (if endpoint H F r.ticks=H.q then v F r.assignment else endpoint H F r.ticks==H.q+1)

def N (E F:Bits) (r:Reply):Bool:=
  match parseMarked .decision E,unmark F with
  | some H,some _=>endpoint H F r.ticks==H.q+1
  | _,_=>false

def Q (E:Bits) (d:Nat) (F w:Bits) (r:Reply):Bool:=
  R E d F r && !(N E F r && v F w)

theorem Q_factor (E:Bits) (d:Nat) (F w:Bits) (r:Reply):
    Q E d F w r=true ↔ R E d F r=true ∧ (N E F r=true → v F w=false):=by
  unfold Q
  cases hN:N E F r <;> cases hv:v F w <;> simp [hN,hv]

theorem empty_invalid (F:Bits):v F []=false:=by
  simp [v,ATG.PaperII.RawParser.verify,ATG.PaperII.RawParser.stripMarker]

theorem no_upgrade (E:Bits) (d:Nat) (F w:Bits) (r:Reply) (hN:N E F r=true) (hv:v F w=true):
    Q E d F w r=false:=by simp [Q,hN,hv]

theorem yes_independent (E:Bits) (d:Nat) (F w:Bits) (r:Reply) (hN:N E F r=false):
    Q E d F w r=R E d F r:=by simp [Q,hN]

theorem active_trace_clock (E F:Bits) (H:Code) (d:Nat) (r:Reply) (rawF:Bits)
    (hE:parseMarked .decision E=some H) (hF:unmark F=some rawF) (hR:R E d F r=true):
    0<d ∧ 0<r.ticks ∧ checkPackedTrace .decision E F r.ticks r.packed=true ∧
    r.ticks≤(rawF.length+2)^d ∧
    firstTerminal (step .decision (some H) rawF) H.q (initial .decision (some H) r.ticks) r.ticks=some r.ticks:=by
  have hd:d≠0:=by intro hz;subst d;simp [R,hE] at hR
  simp only [R,hE,hF,hd,if_false,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hR
  rcases hR with ⟨⟨⟨⟨⟨⟨⟨ht,_⟩,_⟩,_⟩,htrace⟩,hclock⟩,hfirst⟩,_⟩
  have hraw:raw F=rawF:=by simp [raw,hF]
  rw [hraw] at hclock hfirst
  exact ⟨Nat.pos_of_ne_zero hd,ht,htrace,packedClock_sound (by omega) (by omega) hclock,hfirst⟩

/-- Flat expressions refer exclusively to earlier Skolem values; index
and output field are explicit; nested expressions evaluate bottom-up. -/
inductive Expr where
  | literal : Bits→Expr
  | code : Expr
  | witness : Nat→Expr
  | trace : Nat→Expr
  | clock : Nat→Expr
  | take : Nat→Expr→Expr
  | cat : Expr→Expr→Expr
  | ifHead : Expr→Expr→Expr→Expr
  deriving Inhabited

def Eval (E:Bits) (rs:List Reply):Expr→Option Bits
  | .literal w=>some w
  | .code=>some E
  | .witness i=>rs[i]?.map (·.assignment)
  | .trace i=>rs[i]?.map (·.packed)
  | .clock i=>rs[i]?.map (·.clock)
  | .take n t=>(Eval E rs t).map (·.take n)
  | .cat t u=>do
      let x←Eval E rs t
      let y←Eval E rs u
      pure (x++y)
  | .ifHead t u v=>do
      let x←Eval E rs t
      if x.headD false then Eval E rs u else Eval E rs v

structure Call where
  formula : Expr
  challenge : Expr
  reply : Reply

abbrev Pair := Bits × Bits
abbrev Entry := Pair × Reply

def agree (a b:Entry):Bool:=if a.1=b.1 then decide (a.2=b.2) else true

def next (E:Bits) (d:Nat) (hist:List Entry) (c:Call):Option (List Entry):=do
  let F←Eval E (hist.map Prod.snd) c.formula
  let w←Eval E (hist.map Prod.snd) c.challenge
  let e:Entry:=((F,w),c.reply)
  if Q E d F w c.reply && hist.all (agree e) then some (hist++[e]) else none

def run (E:Bits) (d:Nat) (hist:List Entry):List Call→Option (List Entry)
  | []=>some hist
  | c::cs=>(next E d hist c).bind (fun h=>run E d h cs)

def verify (E:Bits) (d:Nat) (cs:List Call):Bool:=(run E d [] cs).isSome

theorem agree_exact (a b:Entry):agree a b=true ↔ (a.1=b.1→a.2=b.2):=by
  unfold agree
  split <;> simp_all

theorem next_congruence (E:Bits) (d:Nat) (hist h':List Entry) (c:Call)
    (hh:next E d hist c=some h') :
    ∃ e:Entry,h'=hist++[e] ∧ (∀ a∈hist,e.1=a.1→e.2=a.2) ∧ Q E d e.1.1 e.1.2 e.2=true:=by
  unfold next at hh
  cases hF:Eval E (hist.map Prod.snd) c.formula <;> simp [hF] at hh
  rename_i F
  cases hw:Eval E (hist.map Prod.snd) c.challenge <;> simp [hw] at hh
  rename_i w
  refine ⟨((F,w),c.reply),hh.2.symm,?_,hh.1.1⟩
  intro a ha he
  rcases a with ⟨⟨x,y⟩,z⟩
  exact (agree_exact _ _).mp (hh.1.2 x y z ha) he

def Good (E:Bits) (d:Nat) (hist:List Entry):Prop:=
  (∀ a∈hist,Q E d a.1.1 a.1.2 a.2=true) ∧
  (∀ a∈hist,∀ b∈hist,a.1=b.1→a.2=b.2)

theorem next_preserves (E:Bits) (d:Nat) (hist h':List Entry) (c:Call)
    (hh:next E d hist c=some h') (hg:Good E d hist):Good E d h':=by
  obtain ⟨e,rfl,hcon,hQ⟩:=next_congruence E d hist h' c hh
  constructor
  · intro a ha
    simp only [List.mem_append,List.mem_singleton] at ha
    rcases ha with h|rfl
    · exact hg.1 a h
    · exact hQ
  · intro a ha b hb he
    simp only [List.mem_append,List.mem_singleton] at ha hb
    rcases ha with ha|rfl <;> rcases hb with hb|rfl
    · exact hg.2 a ha b hb he
    · exact (hcon a ha he.symm).symm
    · exact hcon b hb he
    · rfl

theorem run_preserves (E:Bits) (d:Nat) (hist h':List Entry) (cs:List Call)
    (hh:run E d hist cs=some h') (hg:Good E d hist):Good E d h':=by
  induction cs generalizing hist with
  | nil=>have he:hist=h':=Option.some.inj hh;simpa [←he] using hg
  | cons c cs ih=>
    unfold run at hh
    cases hn:next E d hist c with
    | none=>simp [hn] at hh
    | some h=>exact ih h (by simpa [hn] using hh) (next_preserves E d hist h c hn hg)

theorem all_realized (E:Bits) (d:Nat) (cs:List Call) (h:verify E d cs=true):
    ∃ hist,run E d [] cs=some hist ∧ Good E d hist:=by
  cases hr:run E d [] cs with
  | none=>simp [verify,hr] at h
  | some hist=>exact ⟨hist,rfl,run_preserves E d [] hist cs hr (by simp [Good])⟩

/-- Bit cap on shared code, unary degree and all flattened reply objects;
the fixed diagram syntax is not charged as variable data. -/
def replySize (r:Reply):Nat:=r.ticks+1+r.packed.length+r.clock.length+r.assignment.length

def verifyBounded (B:Nat) (E:Bits) (d:Nat) (cs:List Call):Bool:=
  decide (E.length+d≤B) && cs.all (fun c=>decide (replySize c.reply≤B)) && verify E d cs

theorem bounded_exact (B:Nat) (E:Bits) (d:Nat) (cs:List Call):
    verifyBounded B E d cs=true ↔ E.length+d≤B ∧ (∀ c∈cs,replySize c.reply≤B) ∧ verify E d cs=true:=by
  simp [verifyBounded,List.all_eq_true, Bool.and_eq_true,and_assoc]

/-- Counting theorem for independent YES reply choices: when individual
Q checks pass, an identical argument permits precisely the diagonal. -/
theorem identical_pair (F w:Bits) (a b:Reply):
    agree ((F,w),a) ((F,w),b)=true ↔ a=b:=by simp [agree]

theorem distinct_pair (F w F' w':Bits) (a b:Reply) (hn:(F,w)≠(F',w')):
    agree ((F,w),a) ((F',w'),b)=true:=by simp [agree,hn]

/-- Actual deterministic code: move over first five symbols; inspect
the fifth raw bit (first position distinguishing unit and empty clauses).
No externally supplied truth bit in the transition table. -/
def mixed : Code:=⟨6,(List.range (6*972)).map (fun i=>
  let s:=i/972
  let a:=(i%972)/243
  if s<5 then ⟨s+1,[0,0,0,0,0,2,1,1,1,1,1]⟩
  else ⟨if a=2 then 6 else 7,[0,0,0,0,0,1,1,1,1,1,1]⟩)⟩

def Hyes:Code:=ATG.PaperII.PositiveNativeRecord1276.Standalone.simple 1 1
def Hno:Code:=ATG.PaperII.PositiveNativeRecord1276.Standalone.simple 1 2
def Fno:Bits:=ATG.PaperII.encodeCNF [[]]
def Fyes:Bits:=ATG.PaperII.encodeCNF [[⟨0,true⟩]]
def aYes:Bits:=[true,true]
def noReply:Reply:=choose mixed Fno 2 6 []
def yesReply:Reply:=choose mixed Fyes 2 6 aYes

def sample :List Call:=[
  ⟨.literal Fno,.literal [],noReply⟩,
  ⟨.literal Fyes,.take 1 (.trace 0),yesReply⟩,
  ⟨.literal Fyes,.take 1 (.trace 0),yesReply⟩,
  ⟨.literal Fyes,.witness 1,yesReply⟩]

def Ftaut:Bits:=ATG.PaperII.encodeCNF [[⟨0,true⟩,⟨0,false⟩]]
def replyFalse:Reply:=choose mixed Ftaut 2 6 [false,true]
def replyTrue:Reply:=choose mixed Ftaut 2 6 [true,true]

/-- Same formula, different original arguments; later nested calls
force the two separate YES assignments to disagree. -/
def cacheExample (a b:Bool):List Call:=
  let reply (x:Bool):Reply:=choose Hyes Ftaut 2 1 [x,true]
  [⟨.literal Ftaut,.literal [],reply a⟩,
   ⟨.literal Ftaut,.literal aYes,reply b⟩,
   ⟨.ifHead (.witness 0) (.literal Fno) (.literal Ftaut),.literal [false],reply false⟩,
   ⟨.ifHead (.witness 1) (.literal Ftaut) (.literal Fno),.literal [false],reply false⟩]

#print axioms active_trace_clock
#print axioms Q_factor
#print axioms next_congruence
#print axioms all_realized
#print axioms bounded_exact
end ATG.PaperII.FiniteDiagram1470
