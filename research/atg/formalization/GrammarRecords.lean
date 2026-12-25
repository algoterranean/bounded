import Std
import Std.Tactic

/-! Ordinary CNF rule lists and actual finite derivations for the
doubling grammar of Paper I (S=0, A_i=i+1). -/
namespace ATG.GrammarRecords

inductive Rule where
  | terminal : Nat → Bool → Rule
  | binary : Nat → Nat → Nat → Rule
  deriving DecidableEq, Repr

def gRules (J : Nat) : List Rule :=
  [.terminal 0 false,.terminal 1 false] ++
  (List.range J).map (fun i => .binary 0 (i+1) (i+1)) ++
  (List.range (J-1)).map (fun i => .binary (i+2) (i+1) (i+1))

theorem rule_count (J : Nat) (hJ : 1≤J) : (gRules J).length=2*J+1 := by
  simp [gRules]
  omega

theorem terminal_rule (J a : Nat) (b : Bool) :
    .terminal a b ∈ gRules J ↔ (a=0 ∨ a=1) ∧ b=false := by
  simp [gRules]
  grind

theorem binary_rule (J a b c : Nat) :
    .binary a b c ∈ gRules J ↔
      b=c ∧ 0<b ∧ b≤J ∧ (a=0 ∨ (a=b+1 ∧ a≤J)) := by
  simp [gRules,List.mem_map]
  constructor
  · rintro (⟨i,hi,rfl,rfl,rfl⟩|⟨i,hi,rfl,rfl,rfl⟩) <;> omega
  · rintro ⟨rfl,hb,hJ,ha|⟨ha,ha'⟩⟩
    · exact Or.inl ⟨b-1,by omega,ha.symm,by omega,by omega⟩
    · exact Or.inr ⟨b-1,by omega,by omega,by omega,by omega⟩

theorem replicate_add {α : Type} (m n : Nat) (x : α) : List.replicate (m+n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih]
    rfl

/-- Actual ordinary parse-tree semantics over a finite list of CNF rules.
A binary node has two independent actual subtrees and concatenated words. -/
inductive Derive (rules : List Rule) : Nat → List Bool → Prop where
  | leaf {a b} : Rule.terminal a b ∈ rules → Derive rules a [b]
  | branch {a b c u v} : Rule.binary a b c ∈ rules → Derive rules b u →
      Derive rules c v → Derive rules a (u++v)

theorem derive_shape {J a : Nat} {w : List Bool} (hJ : 1≤J)
    (h : Derive (gRules J) a w) :
    w=List.replicate w.length false ∧
      ((a=0 ∧ ∃ k≤J, w.length=2^k) ∨
       (0<a ∧ a≤J ∧ w.length=2^(a-1))) := by
  induction h with
  | @leaf a b hr =>
    obtain ⟨ha, rfl⟩ := (terminal_rule J a b).mp hr
    refine ⟨rfl,?_⟩
    rcases ha with rfl|rfl
    · exact Or.inl ⟨rfl,0,by omega,rfl⟩
    · exact Or.inr ⟨by omega,hJ,rfl⟩
  | @branch a b c u v hr hu hv ihu ihv =>
    obtain ⟨rfl,hb,hbJ,ha⟩ := (binary_rule J a b c).mp hr
    have h1 := ihu.2.resolve_left (fun h => by omega)
    have h2 := ihv.2.resolve_left (fun h => by omega)
    have hsum : (u++v).length=2^b := by
      simp only [List.length_append,h1.2.2,h2.2.2]
      have he : 2^b = 2^(b-1)*2 := calc
        2^b = 2^(b-1+1) := by congr; omega
        _ = _ := Nat.pow_succ _ _
      rw [he]
      omega
    refine ⟨?_,?_⟩
    · rw [List.length_append,replicate_add]
      exact (congrArg (fun x => x ++ v) ihu.1).trans (congrArg (fun x => List.replicate u.length false ++ x) ihv.1)
    · rcases ha with rfl|⟨rfl,ha⟩
      · exact Or.inl ⟨rfl,b,hbJ,hsum⟩
      · exact Or.inr ⟨by omega,ha,by simpa using hsum⟩

theorem derive_A (J i : Nat) (hi : i<J) :
    Derive (gRules J) (i+1) (List.replicate (2^i) false) := by
  induction i with
  | zero =>
    exact Derive.leaf ((terminal_rule J 1 false).mpr ⟨Or.inr rfl,rfl⟩)
  | succ i ih =>
    have hr : Rule.binary (i+2) (i+1) (i+1) ∈ gRules J :=
      (binary_rule J _ _ _).mpr ⟨rfl,by omega,by omega,Or.inr ⟨rfl,by omega⟩⟩
    have hd := Derive.branch hr (ih (by omega)) (ih (by omega))
    have he : 2^(i+1)=2^i+2^i := by rw [Nat.pow_succ]; omega
    rw [he,replicate_add]
    exact hd

theorem derive_start (J k : Nat) (hk : k≤J) :
    Derive (gRules J) 0 (List.replicate (2^k) false) := by
  cases k with
  | zero => exact Derive.leaf ((terminal_rule J 0 false).mpr ⟨Or.inl rfl,rfl⟩)
  | succ k =>
    have hr : Rule.binary 0 (k+1) (k+1) ∈ gRules J :=
      (binary_rule J _ _ _).mpr ⟨rfl,by omega,hk,Or.inl rfl⟩
    have hd := Derive.branch hr (derive_A J k (by omega)) (derive_A J k (by omega))
    have he : 2^(k+1)=2^k+2^k := by rw [Nat.pow_succ]; omega
    rw [he,replicate_add]
    exact hd

theorem grammar_exact (J : Nat) (hJ : 1≤J) (w : List Bool) :
    Derive (gRules J) 0 w ↔ ∃ k≤J, w=List.replicate (2^k) false := by
  constructor
  · intro h
    obtain ⟨hw,hshape⟩ := derive_shape hJ h
    obtain ⟨_,k,hk,he⟩ := hshape.resolve_right (fun h => by omega)
    exact ⟨k,hk,hw.trans (congrArg (fun n => List.replicate n false) he)⟩
  · rintro ⟨k,hk,rfl⟩
    exact derive_start J k hk

/-- Fixed-width base-two fields, most-significant bit first. -/
def field (w n : Nat) : List Bool :=
  match w with
  | 0 => []
  | k+1 => decide (2^k ≤ n) :: field k (n % (2^k))

def value : List Bool → Nat
  | [] => 0
  | b :: r => (if b then 2^r.length else 0) + value r

theorem field_length (w n : Nat) : (field w n).length=w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [field,ih]

theorem field_value (w n : Nat) (h : n<2^w) : value (field w n)=n := by
  induction w generalizing n with
  | zero =>
    have hn : n=0 := by simpa using h
    simpa [field,value,hn]
  | succ w ih =>
    have hp : 0<2^w := Nat.two_pow_pos _
    have hr := ih (n % 2^w) (Nat.mod_lt n hp)
    simp only [field,value,field_length,hr,decide_eq_true_eq]
    by_cases hb : 2^w≤n
    · simp only [hb,if_true]
      have hh : n / 2^w=1 := by
        apply Nat.div_eq_of_lt_le
        · simpa using hb
        · rw [Nat.pow_succ] at h
          simpa [Nat.mul_comm] using h
      have hd := Nat.mod_add_div n (2^w)
      rw [hh,Nat.mul_one] at hd
      omega
    · simp [hb,Nat.mod_eq_of_lt (by omega : n<2^w)]

def width (q : Nat) := q.log2+1

theorem field_room (q : Nat) (hq : q>0) : q<2^(width q) :=
  ((Nat.log2_eq_iff (by omega : q≠0)).mp rfl).2

def ruleWidth (q : Nat) := 3*(width q)+2

/-- Literal record: binary tag, three MSB fields, terminal-value bit.
Terminal unused rhs fields and binary unused terminal-value bit are zero. -/
def encodeRule (q : Nat) : Rule → List Bool
  | .terminal a t => [false] ++ field (width q) a ++ field (width q) 0 ++ field (width q) 0 ++ [t]
  | .binary a b c => [true] ++ field (width q) a ++ field (width q) b ++ field (width q) c ++ [false]

def ValidRule (q : Nat) : Rule → Prop
  | .terminal a _ => a<q
  | .binary a b c => a<q ∧ b<q ∧ c<q

theorem encodeRule_length (q : Nat) (r : Rule) :
    (encodeRule q r).length=ruleWidth q := by
  cases r <;> simp [encodeRule,field_length,ruleWidth] <;> omega

theorem gRules_valid (J : Nat) (r : Rule) (h : r∈gRules J) (hJ : 1≤J) :
    ValidRule (J+1) r := by
  cases r with
  | terminal a b =>
    have h' := (terminal_rule J a b).mp h
    rcases h'.1 with h0|h1 <;> simp [ValidRule] <;> omega
  | binary a b c =>
    have h' := (binary_rule J a b c).mp h
    simp [ValidRule]
    rcases h'.2.2.2 with h0 | ⟨h1,h2⟩ <;> omega

/-- Parse a fixed-width literal record, reject malformed names and unused fields. -/
def decodeRule (q : Nat) (r : List Bool) : Option Rule :=
  let w := width q
  let tag := r.head?.getD false
  let body := r.drop 1
  let a := value (body.take w)
  let r1 := body.drop w
  let b := value (r1.take w)
  let r2 := r1.drop w
  let c := value (r2.take w)
  let t := (r2.drop w).head?.getD false
  if r.length ≠ ruleWidth q then none else
  if tag then
    if a<q ∧ b<q ∧ c<q ∧ t=false then some (.binary a b c) else none
  else
    if a<q ∧ b=0 ∧ c=0 then some (.terminal a t) else none

theorem take_field (w n : Nat) (r : List Bool) :
    (field w n ++ r).take w = field w n := by
  rw [List.take_append_of_le_length (by simp [field_length])]
  exact List.take_of_length_le (by simp [field_length])

theorem drop_field (w n : Nat) (r : List Bool) :
    (field w n ++ r).drop w = r := List.drop_left' (field_length w n)

theorem decodeRule_encode (q : Nat) (r : Rule) (hq : q>0) (hr : ValidRule q r) :
    decodeRule q (encodeRule q r) = some r := by
  have hw := field_room q hq
  have hv : ∀ n<q, value (field (width q) n)=n := fun n hn => field_value _ _ (by omega)
  cases r with
  | terminal a t =>
    change a<q at hr
    have hlen := encodeRule_length q (.terminal a t)
    simp [decodeRule,encodeRule,List.append_assoc,take_field,drop_field,
      hv a hr,hv 0 hq,hr,field_length,ruleWidth]
    all_goals omega
  | binary a b c =>
    change a<q ∧ b<q ∧ c<q at hr
    have hlen := encodeRule_length q (.binary a b c)
    simp [decodeRule,encodeRule,List.append_assoc,take_field,drop_field,
      hv a hr.1,hv b hr.2.1,hv c hr.2.2,hr,field_length,ruleWidth]
    all_goals omega

def body (q : Nat) (rules : List Rule) : List Bool :=
  rules.flatMap (encodeRule q)

theorem body_length (q : Nat) (rules : List Rule) :
    (body q rules).length = rules.length * ruleWidth q := by
  induction rules with
  | nil => simp [body]
  | cons r rs ih =>
    simp only [body,List.flatMap_cons,List.length_append,encodeRule_length,List.length_cons]
    rw [show (List.flatMap (encodeRule q) rs).length = rs.length * ruleWidth q from ih]
    rw [Nat.succ_mul]
    omega

def decodeRows (q : Nat) : Nat → List Bool → Option (List Rule)
  | 0, r => if r=[] then some [] else none
  | k+1, r => do
    let hd ← decodeRule q (r.take (ruleWidth q))
    let tl ← decodeRows q k (r.drop (ruleWidth q))
    pure (hd::tl)

theorem decodeRows_body (q : Nat) (hq : q>0) (rules : List Rule)
    (hv : ∀ r∈rules,ValidRule q r) :
    decodeRows q rules.length (body q rules) = some rules := by
  induction rules with
  | nil => rfl
  | cons r rs ih =>
    have h1 := decodeRule_encode q r hq (hv r (by simp))
    have h2 := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    have ht : ((encodeRule q r) ++ body q rs).take (ruleWidth q)=encodeRule q r := by
      rw [List.take_append_of_le_length (by simp [encodeRule_length])]
      exact List.take_of_length_le (by simp [encodeRule_length])
    have hd : ((encodeRule q r) ++ body q rs).drop (ruleWidth q)=body q rs :=
      List.drop_left' (encodeRule_length _ _)
    change (decodeRule q (((encodeRule q r) ++ body q rs).take (ruleWidth q)) >>= fun h =>
      (decodeRows q rs.length (((encodeRule q r) ++ body q rs).drop (ruleWidth q))) >>= fun t =>
        pure (h::t)) = some (r::rs)
    rw [ht,hd,h1,h2]
    rfl

/-- Unary variable count followed by delimiter false, epsilon flag, rule
records, and final true marker preserving the raw word's exact length. -/
def encodeGrammar (q : Nat) (eps : Bool) (rules : List Rule) : List Bool :=
  List.replicate q true ++ [false,eps] ++ body q rules ++ [true]

def readHeader : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::r => some (0,r)
  | true::r => (readHeader r).map (fun (q,t) => (q+1,t))

theorem readHeader_exact (q : Nat) (r : List Bool) :
    readHeader (List.replicate q true ++ false::r) = some (q,r) := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ,readHeader,ih]

def noStartRhs (r : Rule) : Bool :=
  match r with | .terminal _ _ => true | .binary _ b c => decide (b≠0 ∧ c≠0)

def decodeGrammar (w : List Bool) : Option (Nat × Bool × List Rule) := do
  let (q,r) ← readHeader w
  if q=0 then none else
  let eps ← r.head?
  let tail := r.drop 1
  if tail.getLast? ≠ some true then none else
  let b := tail.dropLast
  let rules ← decodeRows q (b.length / ruleWidth q) b
  if eps && !(rules.all noStartRhs) then none else
  pure (q,eps,rules)

theorem decodeGrammar_noeps (q : Nat) (hq : q>0) (rules : List Rule)
    (hv : ∀ r∈rules,ValidRule q r) :
    decodeGrammar (encodeGrammar q false rules) = some (q,false,rules) := by
  have hheader := readHeader_exact q (false::body q rules++[true])
  have hr := decodeRows_body q hq rules hv
  have hw : ruleWidth q>0 := by unfold ruleWidth; omega
  unfold decodeGrammar encodeGrammar
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  simp only [List.cons_append,List.append_assoc] at hheader
  rw [hheader]
  have hn : q≠0 := by omega
  simp [hn,body_length,Nat.mul_comm rules.length (ruleWidth q),Nat.mul_div_cancel_left _ hw,hr]

def code (J : Nat) : List Bool := encodeGrammar (J+1) false (gRules J)

theorem code_decodes (J : Nat) (hJ : 1≤J) :
    decodeGrammar (code J) = some (J+1,false,gRules J) :=
  decodeGrammar_noeps _ (by omega) _ (fun r h => gRules_valid J r h hJ)

theorem code_length (J : Nat) (hJ : 1≤J) :
    (code J).length = J+4 + (2*J+1)*ruleWidth (J+1) := by
  simp [code,encodeGrammar,body_length,rule_count J hJ]
  omega

#print axioms replicate_add
#print axioms field_length
#print axioms field_value
#print axioms field_room
#print axioms encodeRule_length
#print axioms gRules_valid
#print axioms take_field
#print axioms drop_field
#print axioms decodeRule_encode
#print axioms body_length
#print axioms decodeRows_body
#print axioms readHeader_exact
#print axioms decodeGrammar_noeps
#print axioms code_decodes
#print axioms code_length
#print axioms rule_count
#print axioms terminal_rule
#print axioms binary_rule
#print axioms derive_shape
#print axioms derive_A
#print axioms derive_start
#print axioms grammar_exact
end ATG.GrammarRecords
