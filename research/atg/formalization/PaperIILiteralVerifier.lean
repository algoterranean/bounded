import PaperII
import PaperIIDynamicLCC
/-! Assignment-specialized, polynomial-size finite control for the original
marked CNF language. The certificate is literal in the emitted table, not in
a supplied verdict. No SAT oracle or abstract correctness premise. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.LiteralVerifier
open PaperI.Native ATG.PaperII ATG.PaperII.RawParser
open ATG.PaperII.Loader ATG.PaperII.FiniteList ATG.PaperII.DynamicStages
abbrev Bits := PaperI.Native.Bits

/-- Modes 0=outside clause, 1=inside, 2/3=name positive/negative,
4=permanent reject. The two flags indicate a hit in the current clause
and that some completed name has reached exactly the assignment width. -/
structure S where
  n : Nat
  mode : Nat
  hit : Bool
  wide : Bool
  deriving DecidableEq, Repr

def initialS (a : Bits) : S := ⟨0,0,false,a.isEmpty⟩
def bad : S := ⟨0,4,false,false⟩
def bounded (a : Bits) (s : S) : Prop := s.n≤a.length ∧ s.mode<5

def tok (a : Bits) (s : S) (v : Nat) : S :=
  if s.mode=0 ∧ v=0 then ⟨0,1,false,s.wide⟩
  else if s.mode=1 ∧ v=1 ∧ s.hit then ⟨0,0,false,s.wide⟩
  else if s.mode=1 ∧ (v=2 ∨ v=3) then ⟨0,v,s.hit,s.wide⟩
  else if (s.mode=2 ∨ s.mode=3) ∧ v=4 ∧ s.n<a.length then
    ⟨s.n+1,s.mode,s.hit,s.wide⟩
  else if (s.mode=2 ∨ s.mode=3) ∧ v=5 ∧ 0<s.n ∧ s.n≤a.length then
    ⟨0,1,s.hit || (a.getD (s.n-1) false == (s.mode=2)),s.wide || (s.n==a.length)⟩
  else bad

def accepted (s : S) : Bool := (s.mode==0) && s.wide

def runTokens (a : Bits) : Bits → S → Bool
  | [true],s => accepted s
  | x::y::z::r,s => runTokens a r (tok a s (4*bitNat x+2*bitNat y+bitNat z))
  | _,_ => false

theorem tok_bound (a : Bits) (s : S) (v : Nat) (_h : bounded a s) :
    bounded a (tok a s v) := by
  unfold tok
  split
  · simp [bounded]
  · split
    · simp [bounded]
    · split
      · simp [bounded]; omega
      · split
        · simp [bounded]; omega
        · split
          · simp [bounded]
          · simp [bounded,bad]

theorem bad_absorbs (a : Bits) (v : Nat) : tok a bad v=bad := by
  simp [tok,bad]

theorem reject_absorbs (a : Bits) (w : Bits) : runTokens a w bad=false := by
  match w with
  | [] => rfl
  | [false] => rfl
  | [true] => rfl
  | [x,y] => cases x <;> cases y <;> rfl
  | x::y::z::r =>
    rw [runTokens,bad_absorbs]
    exact reject_absorbs a r

/-- Binary buffering: phase 0 means no pending bits, 1/2 represent one
pending bit, 3..6 represent two. A final singleton one is phase 2. -/
structure B where
  s : S
  phase : Nat
  deriving DecidableEq, Repr

def readBit (a : Bits) (b : B) (x : Bool) : B :=
  if b.phase=0 then ⟨b.s,1+bitNat x⟩
  else if b.phase<3 then ⟨b.s,3+2*(b.phase-1)+bitNat x⟩
  else ⟨tok a b.s (2*(b.phase-3)+bitNat x),0⟩

def acceptBits (b : B) : Bool := (b.phase==2) && accepted b.s

def initialB (a : Bits) : B := ⟨initialS a,0⟩
def bitRun (a : Bits) (w : Bits) (b : B) : B := w.foldl (readBit a) b

theorem bitRun_token (a : Bits) (s : S) (x y z : Bool) (r : Bits) :
    bitRun a (x::y::z::r) ⟨s,0⟩ =
      bitRun a r ⟨tok a s (4*bitNat x+2*bitNat y+bitNat z),0⟩ := by
  cases x <;> cases y <;> cases z <;> rfl

theorem bits_eq_tokens (a : Bits) (w : Bits) (s : S) :
    acceptBits (bitRun a w ⟨s,0⟩)=runTokens a w s := by
  match w with
  | [] => rfl
  | [false] => rfl
  | [true] => rfl
  | [x,y] => cases x <;> cases y <;> rfl
  | x::y::z::r =>
    rw [bitRun_token,runTokens]
    exact bits_eq_tokens a r _

/-- An explicit mixed radix encoder with 140 states per unary width.
No noncomputable enumerator, and no exponential truth table. -/
def N (a : Bits) : Nat := 140*(a.length+1)
def index (b : B) : Nat :=
  140*b.s.n+28*b.s.mode+14*bitNat b.s.hit+7*bitNat b.s.wide+b.phase
def decode (k : Nat) : B :=
  ⟨⟨k/140,k%140/28,decide (k%28/14=1),decide (k%14/7=1)⟩,k%7⟩

def bb (a : Bits) (b : B) : Prop := bounded a b.s ∧ b.phase<7

theorem index_bound (a : Bits) (b : B) (h : bb a b) : index b<N a := by
  rcases b with ⟨⟨n,m,hb,wb⟩,p⟩
  cases hb <;> cases wb <;> simp [bb,bounded,index,N,bitNat] at * <;> omega

theorem decode_index (a : Bits) (b : B) (h : bb a b) : decode (index b)=b := by
  rcases b with ⟨⟨n,m,hb,wb⟩,p⟩
  cases hb <;> cases wb <;> simp [bb,bounded,index,decode,bitNat] at * <;>
    first | omega | congr 1 <;> omega

theorem decode_bound (a : Bits) (k : Nat) (h : k<N a) : bb a (decode k) := by
  simp [bb,bounded,decode,N] at *
  omega

theorem initial_bound (a : Bits) : bb a (initialB a) := by
  simp [bb,bounded,initialB,initialS]

theorem read_bound (a : Bits) (b : B) (x : Bool) (h : bb a b) :
    bb a (readBit a b x) := by
  have hs := h.1
  have hp := h.2
  unfold readBit
  split
  · exact ⟨hs,by cases x <;> simp [bitNat]⟩
  · split
    · exact ⟨hs,by cases x <;> simp [bitNat] <;> omega⟩
    · exact ⟨tok_bound a _ _ hs,by simp⟩

theorem bitRun_bound (a : Bits) (w : Bits) (b : B) (h : bb a b) :
    bb a (bitRun a w b) := by
  induction w generalizing b with
  | nil => exact h
  | cons x r ih => exact ih _ (read_bound a b x h)

/-- The actual consumed grammar prefix, including an incomplete
literal, is reconstructible from the raw parser's state. -/
def consumed : RawParser.State → Bits
  | .outside cs => (cs.reverse.map encodeClause).flatten
  | .inside cs ls => (cs.reverse.map encodeClause).flatten++tokenOpen++(ls.reverse.map encodeLiteral).flatten
  | .name cs ls p n => (cs.reverse.map encodeClause).flatten++tokenOpen++
        (ls.reverse.map encodeLiteral).flatten++(if p then tokenPos else tokenNeg)++
        (List.replicate n tokenStroke).flatten

theorem scan_prefix (w : Bits) (s : RawParser.State) (f : CNF) :
    scan w s=some f → encodeCNF f=consumed s++w := by
  induction w,s using RawParser.scan.induct with
  | case1 cs =>
    intro h
    have hf:cs.reverse=f := Option.some.inj h
    subst f
    rfl
  | case2 r cs ih =>
    intro h
    have hh:=ih h
    simpa [consumed,tokenOpen,List.append_assoc] using hh
  | case3 r cs ls ih =>
    intro h
    have hh:=ih h
    simpa [consumed,encodeClause,tokenClose,List.append_assoc] using hh
  | case4 p r cs ls ih =>
    intro h
    have hh:=ih h
    cases p <;> simpa [consumed,tokenPos,tokenNeg,List.append_assoc] using hh
  | case5 r cs ls p n ih =>
    intro h
    have hh:=ih h
    simpa [consumed,List.replicate_succ',tokenStroke,List.append_assoc] using hh
  | case6 r cs ls p n ih =>
    intro h
    have hh:=ih h
    simpa [consumed,encodeLiteral,tokenEnd,List.append_assoc] using hh
  | case7 w s h1 h2 h3 h4 h5 h6 =>
    intro h
    rw [RawParser.scan.eq_7 _ _ h1 h2 h3 h4 h5 h6] at h
    contradiction

theorem parse_eq_scan (w : Bits) : parse w=scan w (.outside []) := by
  unfold parse
  split
  · rename_i he; exact he.symm
  · rename_i f hf
    have hh:=scan_prefix w (.outside []) f hf
    simp [consumed] at hh
    simp [hh,hf]

theorem foldMax_add {α : Type} (v : α→Nat) (xs : List α) (k : Nat) :
    xs.foldl (fun n x=>max n (v x)) k = max k (xs.foldl (fun n x=>max n (v x)) 0) := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,Nat.zero_max]
    rw [ih (max k (v x)),ih (v x),Nat.max_assoc]

theorem cw_cons (l : Literal) (ls : List Literal) :
    clauseWidth (l::ls)=max (l.zeroBasedName+1) (clauseWidth ls) := by
  simp only [clauseWidth,List.foldl_cons,Nat.zero_max]
  exact foldMax_add _ _ _

theorem fw_cons (c : List Literal) (cs : CNF) :
    formulaWidth (c::cs)=max (clauseWidth c) (formulaWidth cs) := by
  simp only [formulaWidth,List.foldl_cons,Nat.zero_max]
  exact foldMax_add _ _ _

theorem cw_reverse (ls : List Literal) : clauseWidth ls.reverse=clauseWidth ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.reverse_cons,clauseWidth,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change max (clauseWidth ls.reverse) (l.zeroBasedName+1)=clauseWidth (l::ls)
    rw [ih,cw_cons,Nat.max_comm]

theorem fw_reverse (cs : CNF) : formulaWidth cs.reverse=formulaWidth cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.reverse_cons,formulaWidth,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change max (formulaWidth cs.reverse) (clauseWidth c)=formulaWidth (c::cs)
    rw [ih,fw_cons,Nat.max_comm]

def allHit (a : Bits) (cs : CNF) : Bool := cs.all (fun c=>c.any (litTrue a))
def wid (cs : CNF) (ls : List Literal) := max (formulaWidth cs) (clauseWidth ls)
def good (a : Bits) (cs : CNF) (ls : List Literal) : Prop :=
  allHit a cs=true ∧ wid cs ls≤a.length

instance (a : Bits) (cs : CNF) (ls : List Literal) : Decidable (good a cs ls) :=
  inferInstanceAs (Decidable (_∧_))

def mini (a : Bits) (cs : CNF) (ls : List Literal) (m n : Nat) : S :=
  if good a cs ls ∧ n≤a.length then
    ⟨n,m,ls.any (litTrue a),wid cs ls==a.length⟩ else bad

def summary (a : Bits) : RawParser.State→S
  | .outside cs => mini a cs [] 0 0
  | .inside cs ls => mini a cs ls 1 0
  | .name cs ls p n => mini a cs ls (if p then 2 else 3) n

theorem initial_summary (a : Bits) : summary a (.outside [])=initialS a := by
  cases a <;> rfl

theorem summary_open (a : Bits) (cs : CNF) :
    tok a (summary a (.outside cs)) 0=summary a (.inside cs []) := by
  by_cases hg:good a cs [] <;> simp [summary,mini,hg,tok,bad]

theorem wid_close (cs : CNF) (ls : List Literal) :
    wid (ls.reverse::cs) []=wid cs ls := by
  unfold wid
  rw [fw_cons,cw_reverse]
  change max (max (clauseWidth ls) (formulaWidth cs)) 0=_
  rw [Nat.max_zero,Nat.max_comm]

theorem allHit_close (a : Bits) (cs : CNF) (ls : List Literal) :
    allHit a (ls.reverse::cs)= (ls.any (litTrue a) && allHit a cs) := by
  simp [allHit]

theorem summary_close (a : Bits) (cs : CNF) (ls : List Literal) :
    tok a (summary a (.inside cs ls)) 1=summary a (.outside (ls.reverse::cs)) := by
  have hh:good a (ls.reverse::cs) [] ↔ good a cs ls ∧ ls.any (litTrue a)=true := by
    simp only [good,wid_close,allHit_close,Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨⟨h2,h3⟩,h1⟩
    · rintro ⟨⟨h2,h3⟩,h1⟩; exact ⟨⟨h1,h2⟩,h3⟩
  simp only [summary,mini,hh,wid_close,Nat.zero_le,and_true,List.any_nil]
  by_cases hg:good a cs ls <;> by_cases hl:ls.any (litTrue a)=true <;>
    simp [hg,hl,tok,bad]

theorem summary_sign (a : Bits) (cs : CNF) (ls : List Literal) (p : Bool) :
    tok a (summary a (.inside cs ls)) (if p then 2 else 3)=summary a (.name cs ls p 0) := by
  by_cases hg:good a cs ls <;> cases p <;> simp [summary,mini,hg,tok,bad]

theorem summary_stroke (a : Bits) (cs : CNF) (ls : List Literal) (p : Bool) (n : Nat) :
    tok a (summary a (.name cs ls p n)) 4=summary a (.name cs ls p (n+1)) := by
  by_cases hg:good a cs ls <;> by_cases hn:n≤a.length <;> by_cases ht:n<a.length <;>
    cases p <;> simp [summary,mini,hg,hn,ht,tok,bad] <;> omega

theorem wid_lit (cs : CNF) (ls : List Literal) (l : Literal) :
    wid cs (l::ls)=max (l.zeroBasedName+1) (wid cs ls) := by
  simp [wid,cw_cons,Nat.max_left_comm]

theorem lit_getD (a : Bits) (n : Nat) (p : Bool) (hn:n<a.length) :
    litTrue a ⟨n,p⟩=(a.getD n false==p) := by
  simp [litTrue,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn]

theorem wide_max (x y k : Nat) (hx:x≤k) (hy:y≤k) :
    (max x y == k)=( (y==k) || (x==k)) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.max_def]
  split <;> omega

theorem summary_end (a : Bits) (cs : CNF) (ls : List Literal) (p : Bool) (n : Nat) :
    tok a (summary a (.name cs ls p (n+1))) 5=
      summary a (.inside cs (⟨n,p⟩::ls)) := by
  have hh:good a cs (⟨n,p⟩::ls) ↔ good a cs ls ∧ n+1≤a.length := by
    simp only [good,wid_lit,Nat.max_le]
    constructor
    · rintro ⟨h1,h2,h3⟩; exact ⟨⟨h1,h3⟩,h2⟩
    · rintro ⟨⟨h1,h3⟩,h2⟩; exact ⟨h1,h2,h3⟩
  simp only [summary,mini,hh,Nat.zero_le,and_true]
  by_cases hg:good a cs ls <;> by_cases hn:n+1≤a.length
  · have hlt:n<a.length := by omega
    have hw:wid cs ls≤a.length := hg.2
    cases p <;> simp [hg,hn,tok,wid_lit,wide_max _ _ _ hn hw,lit_getD a n _ hlt,Bool.or_comm]
  · cases p <;> simp [hg,hn,bad,tok]
  · cases p <;> simp [hg,hn,bad,tok]
  · cases p <;> simp [hg,hn,bad,tok]

def pTok : RawParser.State→Nat→Option RawParser.State
  | .outside cs,0 => some (.inside cs [])
  | .inside cs ls,1 => some (.outside (ls.reverse::cs))
  | .inside cs ls,2 => some (.name cs ls true 0)
  | .inside cs ls,3 => some (.name cs ls false 0)
  | .name cs ls p n,4 => some (.name cs ls p (n+1))
  | .name cs ls p (n+1),5 => some (.inside cs (⟨n,p⟩::ls))
  | _,_ => none

def optionSummary (a : Bits) : Option RawParser.State→S
  | none => bad
  | some s => summary a s

theorem tok_sim (a : Bits) (s : RawParser.State) (v : Nat) :
    tok a (summary a s) v=optionSummary a (pTok s v) := by
  cases s with
  | outside cs =>
    cases v with
    | zero => exact summary_open a cs
    | succ v =>
      by_cases hg:good a cs [] <;> simp [summary,mini,hg,tok,bad,pTok,optionSummary]
  | inside cs ls =>
    cases v with
    | zero => by_cases hg:good a cs ls <;> simp [summary,mini,hg,tok,bad,pTok,optionSummary]
    | succ v =>
      cases v with
      | zero => exact summary_close a cs ls
      | succ v =>
        cases v with
        | zero => exact summary_sign a cs ls true
        | succ v =>
          cases v with
          | zero => exact summary_sign a cs ls false
          | succ v => by_cases hg:good a cs ls <;> simp [summary,mini,hg,tok,bad,pTok,optionSummary]
  | name cs ls p n =>
    by_cases h4:v=4
    · subst v; exact summary_stroke a cs ls p n
    · by_cases h5:v=5
      · subst v
        cases n with
        | zero => by_cases hg:good a cs ls <;> cases p <;> simp [summary,mini,hg,tok,bad,pTok,optionSummary]
        | succ n => exact summary_end a cs ls p n
      · have h: pTok (.name cs ls p n) v = none := by
          cases v with
          | zero => rfl
          | succ v =>
            cases v with
            | zero => rfl
            | succ v =>
              cases v with
              | zero => rfl
              | succ v =>
                cases v with
                | zero => rfl
                | succ v =>
                  cases v with
                  | zero => contradiction
                  | succ v =>
                    cases v with
                    | zero => contradiction
                    | succ v => rfl
        rw [h]
        by_cases hg:good a cs ls <;> by_cases hn:n≤a.length <;> cases p <;>
          simp [summary,mini,hg,hn,h4,h5,tok,bad,optionSummary]

theorem pTok_scan (s : RawParser.State) (x y z : Bool) (r : Bits) :
    scan (x::y::z::r) s=
      (pTok s (4*bitNat x+2*bitNat y+bitNat z)).bind (scan r) := by
  cases s with
  | outside cs => cases x <;> cases y <;> cases z <;> rfl
  | inside cs ls => cases x <;> cases y <;> cases z <;> rfl
  | name cs ls p n => cases n <;> cases x <;> cases y <;> cases z <;> rfl

theorem accepted_summary (a : Bits) (s : RawParser.State) :
    accepted (summary a s) = ((scan [true] s).map (fun f=>semanticVerify f a)).getD false := by
  cases s with
  | outside cs =>
    have hw:wid cs []=formulaWidth cs := by simp [wid,clauseWidth]
    change accepted (summary a (.outside cs))=semanticVerify cs.reverse a
    have hsem:semanticVerify cs.reverse a=((a.length==formulaWidth cs) && allHit a cs) := by
      unfold semanticVerify allHit
      rw [fw_reverse,List.all_reverse]
    rw [hsem]
    by_cases hg:good a cs []
    · have ha:allHit a cs=true := hg.1
      simp only [summary,mini,hg,Nat.zero_le,and_self,if_true,accepted,hw,ha,Bool.and_true]
      apply Bool.eq_iff_iff.mpr
      change (formulaWidth cs==a.length)=true ↔ (a.length==formulaWidth cs)=true
      simp only [beq_iff_eq]
      exact eq_comm
    · have hn:¬(allHit a cs=true ∧ formulaWidth cs≤a.length) := by simpa [good,hw] using hg
      simp only [summary,mini,hg,false_and,if_false,accepted,bad]
      change false=((a.length==formulaWidth cs) && allHit a cs)
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h; contradiction
      · intro h
        have h':a.length=formulaWidth cs ∧ allHit a cs=true := by simpa only [Bool.and_eq_true,beq_iff_eq] using h
        exact False.elim (hn ⟨h'.2,by omega⟩)
  | inside cs ls => by_cases hg:good a cs ls <;> simp [summary,mini,hg,accepted,bad,scan]
  | name cs ls p n =>
    by_cases hg:good a cs ls <;> by_cases hn:n≤a.length <;> cases p <;>
      simp [summary,mini,hg,hn,accepted,bad,scan]

theorem tokens_scan (a w : Bits) (s : RawParser.State) :
    runTokens a w (summary a s)=((scan w s).map (fun f=>semanticVerify f a)).getD false := by
  match w with
  | [] => cases s <;> rfl
  | [false] => cases s <;> rfl
  | [true] => exact accepted_summary a s
  | [x,y] => cases s <;> cases x <;> cases y <;> rfl
  | x::y::z::r =>
    rw [runTokens,pTok_scan,tok_sim]
    cases h:pTok s (4*bitNat x+2*bitNat y+bitNat z) with
    | none => exact reject_absorbs a r
    | some next => exact tokens_scan a r next

theorem tokens_verify (a F : Bits) :
    runTokens a F (initialS a)=RawParser.verify F (a++[true]) := by
  rw [←initial_summary,tokens_scan]
  unfold RawParser.verify
  rw [parse_eq_scan,(stripMarker_iff _ _).mpr rfl]
  cases scan F (.outside []) <;> rfl

#print axioms tok_sim
#print axioms pTok_scan
#print axioms accepted_summary
#print axioms tokens_scan
#print axioms tokens_verify

#print axioms scan_prefix
#print axioms parse_eq_scan
#print axioms foldMax_add
#print axioms cw_cons
#print axioms fw_cons
#print axioms cw_reverse
#print axioms fw_reverse
#print axioms initial_summary
#print axioms summary_open
#print axioms wid_close
#print axioms allHit_close
#print axioms summary_close
#print axioms summary_sign
#print axioms summary_stroke
#print axioms wid_lit
#print axioms lit_getD
#print axioms wide_max
#print axioms summary_end

/-- The native formula input is the marker-stripped payload, exactly
as DynamicLCC.rawV. The physical EOF supplies one virtual marker. -/
def finish (a : Bits) (b : B) : Bool := acceptBits (readBit a b true)

theorem finish_fold (a F : Bits) :
    finish a (bitRun a F (initialB a))=runTokens a (mark F) (initialS a) := by
  have hh:=bits_eq_tokens a (mark F) (initialS a)
  simpa [finish,bitRun,mark,initialB,List.foldl_append] using hh

#print axioms finish_fold

/-- Entry, scan states, two rewind states. Work tapes remain blank.
After the physical right sentinel the chosen rewind state moves back
to the left sentinel before the actual terminal transition. -/
def q (a : Bits) := N a+3
def yesRewind (a : Bits) := N a+1
def noRewind (a : Bits) := N a+2
def action (d mv : Nat) : Row := ⟨d,[0,0,0,0,0,mv,1,1,1,1,1]⟩

def row (a : Bits) (s input : Nat) : Row :=
  if s=0 then action (1+index (initialB a)) 2
  else if s≤N a then
    if input=1 ∨ input=2 then
      action (1+index (readBit a (decode (s-1)) (input==2))) 2
    else action (if input=3 ∧ finish a (decode (s-1)) then yesRewind a else noRewind a) 0
  else if s=yesRewind a then
    if input=0 then action (q a) 1 else action s 0
  else
    if input=0 then action (q a+1) 1 else action s 0

def code (a : Bits) : Code :=
  ⟨q a,(List.range (q a*972)).map (fun j=>row a (j/972) ((j%972)/243))⟩

theorem row_legal (a : Bits) (s input : Nat) (hs : s<q a) :
    rowOK .decision (q a) (row a s input)=true := by
  apply (rowOK_iff _ _ _).mpr
  unfold row
  have hi:=index_bound a _ (initial_bound a)
  by_cases h0:s=0
  · simp [h0,action,fields,q] at *; omega
  · rw [if_neg h0]
    split
    · rename_i hN
      split
      · have hd:=decode_bound a (s-1) (by omega)
        have hb:=index_bound a _ (read_bound a _ (input==2) hd)
        simp [action,fields,q] at *; omega
      · split <;> simp [action,fields,yesRewind,noRewind,q] <;> omega
    · split <;> split <;> simp [action,fields,yesRewind,q] at * <;> omega

theorem code_legal (a : Bits) : Legal .decision (code a) := by
  refine ⟨by simp [code,q],by simp [code,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  apply row_legal
  exact (Nat.div_lt_iff_lt_mul (by decide : 0<972)).mpr (List.mem_range.mp hj)

def cfg (T s ih : Nat) : Config :=
  ⟨s,ih,List.replicate 5 0,List.replicate 5 (List.replicate (T+1) 0),[]⟩

theorem cfg_origin (a : Bits) (T : Nat) :
    initial .decision (some (code a)) T=cfg T 0 0 := by
  have hl: (code a).rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro he
    have hh: (code a).rows.length= q a*972 := (code_legal a).2.1
    rw [he] at hh
    simp [q] at hh
    omega
  simp [initial,hl,cfg,tapes]

theorem scanned_blank (T s ih : Nat) :
    scannedWork .decision (cfg T s ih)=[0,0,0,0,0] := by
  simp [scannedWork,cfg,tapes,List.range_succ,List.replicate_succ]

theorem actual_row (a F : Bits) (T s ih : Nat) (hs : s<q a) :
    actualRule .decision (code a) F (cfg T s ih)=row a s (inputSymbol F ih) := by
  have hh:=inputSymbol_bound F ih
  have hidx : rowIndex .decision (cfg T s ih).state (inputSymbol F (cfg T s ih).inputHead)
      (scannedWork .decision (cfg T s ih)) = s*972+inputSymbol F ih*243 := by
    rw [scanned_blank]; simp [rowIndex,scanCode,decision_scans,cfg]; omega
  let j:= s*972+inputSymbol F ih*243
  have hj:j<q a*972 := by dsimp [j]; omega
  have hq:j/972=s := by dsimp [j]; omega
  have hin:j%972/243=inputSymbol F ih := by dsimp [j]; omega
  unfold actualRule code
  rw [hidx]
  change ((List.range (q a*972)).map (fun j=>row a (j/972) ((j%972)/243))).getD j _=_
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some,hq,hin]

theorem apply_action (F : Bits) (T s ih d mv : Nat) :
    applyRow .decision F (cfg T s ih) (action d mv)=cfg T d (moveInput F.length ih mv) := by
  simp [applyRow,cfg,action,tapes,List.range_succ,List.replicate_succ,appendAction,moveHead]

theorem first_step (a F : Bits) (T : Nat) :
    step .decision (some (code a)) F (cfg T 0 0)=cfg T (1+index (initialB a)) 1 := by
  have hs:0<q a := by simp [q]
  change (if 0<q a then applyRow .decision F (cfg T 0 0) (actualRule .decision (code a) F (cfg T 0 0)) else cfg T 0 0) = _
  rw [if_pos hs,actual_row a F T 0 0 hs]
  simp only [row,if_true]
  rw [apply_action]
  simp [moveInput,moveHead]

theorem scan_step (a F : Bits) (T i : Nat) (b : B) (x : Bool)
    (hb : bb a b) (hi:i<F.length) (hx:F[i]?=some x) :
    step .decision (some (code a)) F (cfg T (1+index b) (i+1))=
      cfg T (1+index (readBit a b x)) (i+2) := by
  have hbN:=index_bound a b hb
  have hs:1+index b<q a := by simp [q]; omega
  have hin:=ATG.PaperII.Comparator.input_at F i (by omega)
  rw [hx] at hin
  change (if 1+index b<q a then applyRow .decision F (cfg T (1+index b) (i+1)) (actualRule .decision (code a) F (cfg T (1+index b) (i+1))) else _) = _
  rw [if_pos hs,actual_row a F T _ _ hs,hin]
  change applyRow .decision F (cfg T (1+index b) (i+1)) (row a (1+index b) (trit x)) = _
  have hh:1+index b≤N a := by omega
  have hrow : row a (1+index b) (trit x)=action (1+index (readBit a b x)) 2 := by
    cases x <;> simp [row,trit,bitNat,hh,decode_index a b hb]
  rw [hrow,apply_action]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega : i+2≤F.length+1)]

def rewind (a : Bits) (b : Bool) := if b then yesRewind a else noRewind a
def terminalState (a : Bits) (b : Bool) := if b then q a else q a+1

theorem end_step (a F : Bits) (T : Nat) (b : B) (hb : bb a b) :
    step .decision (some (code a)) F (cfg T (1+index b) (F.length+1)) =
      cfg T (rewind a (finish a b)) F.length := by
  have hbN:=index_bound a b hb
  have hs:1+index b<q a := by simp [q]; omega
  have hh:1+index b≤N a := by omega
  have hin:inputSymbol F (F.length+1)=3 := by simp [inputSymbol,show ¬ F.length+1≤F.length by omega]
  change (if 1+index b<q a then applyRow .decision F (cfg T _ _) (actualRule .decision (code a) F (cfg T _ _)) else cfg T _ _) = _
  rw [if_pos hs,actual_row a F T _ _ hs,hin]
  have hr:row a (1+index b) 3=action (rewind a (finish a b)) 0 := by
    simp [row,hh,decode_index a b hb,rewind]
  rw [hr,apply_action]
  simp [moveInput,moveHead]

theorem rewind_step (a F : Bits) (T i : Nat) (b : Bool) (hi:i≤F.length) :
    step .decision (some (code a)) F (cfg T (rewind a b) i) =
      cfg T (if i=0 then terminalState a b else rewind a b) (i-1) := by
  have hs:rewind a b<q a := by cases b <;> simp [rewind,yesRewind,noRewind,q]
  have hn:¬rewind a b≤N a := by cases b <;> simp [rewind,yesRewind,noRewind]
  have h0:rewind a b≠0 := by cases b <;> simp [rewind,yesRewind,noRewind]
  change (if rewind a b<q a then applyRow .decision F (cfg T _ _) (actualRule .decision (code a) F (cfg T _ _)) else cfg T _ _) = _
  rw [if_pos hs,actual_row a F T _ _ hs]
  by_cases hz:i=0
  · subst i
    have hr:row a (rewind a b) (inputSymbol F 0)=action (terminalState a b) 1 := by
      cases b <;> simp [row,rewind,yesRewind,noRewind,terminalState,inputSymbol] <;> omega
    rw [hr,apply_action]
    simp [moveInput,moveHead]
  · have hin:inputSymbol F i≠0 := by
      simp [inputSymbol,hz]
      split <;> omega
    have hr:row a (rewind a b) (inputSymbol F i)=action (rewind a b) 0 := by
      cases b <;> simp [row,rewind,yesRewind,noRewind,hin] <;> omega
    rw [hr,apply_action,if_neg hz]
    simp [moveInput,moveHead,Nat.min_eq_right (by omega : i-1≤F.length+1)]

theorem prepend (C : Code) (F : Bits) (c d z : Config) (t : Nat)
    (hc:c.state<C.q) (hd:step .decision (some C) F c=d)
    (hr:Runs C F d t z) : Runs C F c (t+1) z := by
  constructor
  · unfold endAt tr at *
    change ((makeChain _ (step .decision (some C) F c) t).getD t c)=z
    rw [hd,makeChain_getD_at _ _ c _ _ (Nat.le_refl _)]
    exact hr.1
  · intro j hj
    cases j with
    | zero => exact hc
    | succ j =>
      change ((makeChain _ (step .decision (some C) F c) t).getD j c).state<C.q
      rw [hd,makeChain_getD_at _ _ c _ _ (by omega : j≤t)]
      have hrow:=hr.2 j (by omega)
      unfold tr at hrow
      rw [makeChain_getD_at _ _ _ _ _ (by omega : j≤t)] at hrow
      exact hrow

theorem rewind_runs (a F : Bits) (T i : Nat) (b : Bool) (hi:i≤F.length) :
    Runs (code a) F (cfg T (rewind a b) i) (i+1)
      (cfg T (terminalState a b) 0) := by
  induction i with
  | zero =>
    apply prepend _ _ _ (cfg T (terminalState a b) 0) _ 0
    · cases b <;> simp [cfg,rewind,yesRewind,noRewind,code,q]
    · simpa using rewind_step a F T 0 b hi
    · simp [Runs,endAt,tr,makeChain]
  | succ i ih =>
    apply prepend _ _ _ (cfg T (rewind a b) i) _ (i+1)
    · cases b <;> simp [cfg,rewind,yesRewind,noRewind,code,q]
    · simpa using rewind_step a F T (i+1) b hi
    · exact ih (by omega)

/-- Full suffix scanning and the genuine chosen terminal, starting at
the physical scan configuration. -/
theorem scan_runs (a : Bits) (pre r : Bits) (T : Nat) (b : B) (hb:bb a b) :
    Runs (code a) (pre++r) (cfg T (1+index b) (pre.length+1))
      (r.length+(pre++r).length+2)
      (cfg T (terminalState a (finish a (bitRun a r b))) 0) := by
  induction r generalizing pre b with
  | nil =>
    simp only [List.append_nil,List.length_nil,Nat.zero_add,bitRun,List.foldl_nil]
    apply prepend _ _ _ (cfg T (rewind a (finish a b)) pre.length) _ (pre.length+1)
    · have h:=index_bound a b hb
      simp [cfg,code,q]; omega
    · exact end_step a pre T b hb
    · exact rewind_runs a pre T pre.length (finish a b) (Nat.le_refl _)
  | cons x r ih =>
    have hh:pre++x::r=(pre++[x])++r := by simp
    have hx:(pre++x::r)[pre.length]?=some x := by simp
    have hi:pre.length<(pre++x::r).length := by simp
    have hstep:=scan_step a (pre++x::r) T pre.length b x hb hi hx
    have hnext:=ih (pre++[x]) (readBit a b x) (read_bound a b x hb)
    rw [←hh] at hnext
    simp only [List.length_append,List.length_singleton] at hnext
    have htime : (x::r).length+(pre++x::r).length+2 =
        (r.length+(pre++x::r).length+2)+1 := by simp; omega
    rw [htime]
    apply prepend _ _ _ (cfg T (1+index (readBit a b x)) (pre.length+2)) _ _
    · have h:=index_bound a b hb
      simp [cfg,code,q]; omega
    · exact hstep
    · simpa [bitRun,Nat.add_assoc] using hnext

theorem actual_runs (a F : Bits) (T : Nat) :
    Runs (code a) F (initial .decision (some (code a)) T) (2*F.length+3)
      (cfg T (terminalState a (runTokens a (mark F) (initialS a))) 0) := by
  rw [cfg_origin]
  have hh:=scan_runs a [] F T (initialB a) (initial_bound a)
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at hh
  rw [show 2*F.length+3=(F.length+F.length+2)+1 by omega]
  apply prepend _ _ _ (cfg T (1+index (initialB a)) 1) _ _
  · simp [cfg,code,q]
  · exact first_step a F T
  · rw [finish_fold] at hh
    exact hh

/-- Every input obtains a real first terminal and the exact failure
layout required by dynamicStages.checkReady. -/
def report (a F : Bits) (T : Nat) : CheckReport :=
  ⟨2*F.length+3,cfg T (terminalState a (runTokens a (mark F) (initialS a))) 0,[],[]⟩

theorem report_ready (a F : Bits) (T : Nat) : checkReady (code a) F T (report a F T) := by
  refine ⟨by simp [report], actual_runs a F T,?_⟩
  cases h:runTokens a (mark F) (initialS a) with
  | true =>
    left; simp [report,h,cfg,terminalState,code]
  | false =>
    right
    refine ⟨by simp [report,h,cfg,terminalState,code],?_,?_⟩
    · simp [ATG.PaperII.KeyMove.K,report]
    · simp [report,h,cfg,terminalState,code,ATG.PaperII.Loader.shiftConfig,
        ATG.PaperII.KeyMove.initialCfg,ATG.PaperII.KeyMove.cfg,
        ATG.PaperII.KeyMove.blank_tab,ATG.PaperII.KeyMove.symbol_tab T [] (Nat.zero_le _),ATG.PaperII.Comparator.tape]

theorem report_verdict (a F : Bits) (T : Nat) :
    checkOK (code a) (report a F T) ↔ runTokens a (mark F) (initialS a)=true := by
  cases h:runTokens a (mark F) (initialS a) <;> simp [checkOK,report,h,cfg,terminalState,code]

/-- Compile the supplied marked certificate itself. A missing marker
uses an unconditional native rejecting code, never a guessed assignment. -/
def markedCodeFor (a : Bits) : Code :=
  match stripMarker a with
  | none => terminalCode false
  | some bits => code bits

def markedReport (a F : Bits) (T : Nat) : CheckReport :=
  match stripMarker a with
  | none => ⟨1,cfg T 2 0,[],[]⟩
  | some bits => report bits F T

theorem exact_verdict (a F : Bits) (T : Nat) :
    checkOK (code a) (report a F T) ↔ markedVerifierGraph (mark F) (a++[true]) := by
  rw [report_verdict,tokens_verify,RawParser.verify_iff]

theorem marked_legal (a : Bits) : Legal .decision (markedCodeFor a) := by
  unfold markedCodeFor
  split
  · exact terminalCode_legal false
  · exact code_legal _

theorem marked_exact (a F : Bits) (T : Nat) :
    checkOK (markedCodeFor a) (markedReport a F T) ↔ markedVerifierGraph (mark F) a := by
  unfold markedCodeFor markedReport
  cases h:stripMarker a with
  | none =>
    simp [checkOK,cfg,terminalCode]
    intro ⟨bits,hb,rest⟩
    have hh:stripMarker a=some bits := (stripMarker_iff _ _).mpr hb
    rw [h] at hh
    contradiction
  | some bits =>
    have hm:bits++[true]=a := (stripMarker_iff _ _).mp h
    rw [←hm] 
    exact exact_verdict bits F T

theorem marked_ready (a F : Bits) (T : Nat) :
    checkReady (markedCodeFor a) F T (markedReport a F T) := by
  unfold markedCodeFor markedReport
  cases h:stripMarker a with
  | none =>
    change checkReady (terminalCode false) F T ⟨1,cfg T 2 0,[],[]⟩
    refine ⟨by simp,?_,?_⟩
    · have hc:initial .decision (some (terminalCode false)) T=cfg T 0 0 := by
        rw [origin_as_cfg _ T (terminalCode_legal false)]
        simp [ATG.PaperII.Comparator.cfg,ATG.PaperII.Comparator.tape,cfg]
      rw [hc]
      apply prepend _ _ _ (cfg T 2 0) _ 0
      · change 0<1; decide
      · have hr:actualRule .decision (terminalCode false) F (cfg T 0 0)=action 2 1 := by
          unfold actualRule
          rw [scanned_blank]
          simp [terminalCode,rowIndex,scanCode,inputSymbol,cfg,action]
        change applyRow .decision F (cfg T 0 0) (actualRule .decision (terminalCode false) F (cfg T 0 0))=_
        rw [hr,apply_action]
        simp [moveInput,moveHead]
      · simp [Runs,endAt,tr,makeChain]
    · right
      refine ⟨rfl,by simp [ATG.PaperII.KeyMove.K],?_⟩
      simp [cfg,terminalCode,shiftConfig,ATG.PaperII.KeyMove.initialCfg,ATG.PaperII.KeyMove.cfg,
          ATG.PaperII.KeyMove.blank_tab,ATG.PaperII.KeyMove.symbol_tab T [] (Nat.zero_le _),
          ATG.PaperII.Comparator.tape]
  | some bits => exact report_ready bits F T

theorem marked_ticks (a F : Bits) (T : Nat) :
    (markedReport a F T).ticks≤2*F.length+3 := by
  unfold markedReport
  split <;> simp [report]

theorem code_states (a : Bits) : (code a).q=140*(a.length+1)+3 := rfl

theorem marked_states (a : Bits) : (markedCodeFor a).q≤140*(a.length+1)+3 := by
  unfold markedCodeFor
  split
  · simp [terminalCode]
  · rename_i bits h
    have hh:bits++[true]=a := (stripMarker_iff _ _).mp h
    rw [←hh,code_states]
    simp
    omega

/-- Literal raw witness directly closes the positive native program
obligation of DynamicLCC.realizes, for any query and any tape horizon. -/
theorem positive_compilation (a F : Bits) (T : Nat) :
    Legal .decision (code a) ∧
    checkReady (code a) F T (report a F T) ∧
    (checkOK (code a) (report a F T) ↔ DynamicLCC.rawV F a=true) ∧
    (report a F T).ticks=2*F.length+3 := by
  refine ⟨code_legal a,report_ready a F T,?_,rfl⟩
  rw [report_verdict,tokens_verify]
  rfl

theorem code_word_size (a : Bits) :
    let Q:=140*(a.length+1)+3
    (markedCode .decision (code a)).length ≤ Q+2+972*Q*(Q+24) := by
  intro Q
  rw [serialize_length _ _ (code_legal a),code_states]
  change Q+2+Q*972*(width Q+22)≤Q+2+972*Q*(Q+24)
  have hw:width Q≤Q+2 := by
    have := Nat.log2_le_self (Q+1)
    simp [width]; omega
  rw [Nat.mul_comm Q 972]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem code_word_parse (a : Bits) :
    parseMarked .decision (markedCode .decision (code a))=some (code a) :=
  serialize_exact _ _ (code_legal a)

#print axioms positive_compilation
#print axioms code_word_size
#print axioms code_word_parse

#print axioms exact_verdict
#print axioms marked_legal
#print axioms marked_exact
#print axioms marked_ready
#print axioms marked_ticks
#print axioms code_states
#print axioms marked_states

#print axioms end_step
#print axioms rewind_step
#print axioms prepend
#print axioms rewind_runs
#print axioms scan_runs
#print axioms actual_runs
#print axioms report_ready
#print axioms report_verdict

#print axioms row_legal
#print axioms code_legal
#print axioms cfg_origin
#print axioms scanned_blank
#print axioms actual_row
#print axioms apply_action
#print axioms first_step
#print axioms scan_step

#print axioms tok_bound
#print axioms bad_absorbs
#print axioms reject_absorbs
#print axioms bitRun_token
#print axioms bits_eq_tokens
#print axioms index_bound
#print axioms decode_index
#print axioms decode_bound
#print axioms initial_bound
#print axioms read_bound
#print axioms bitRun_bound
end ATG.PaperII.LiteralVerifier
