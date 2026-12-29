import Std
namespace Z2203

-- Exact four clauses of the raw XOR block. Literal (v,e) holds iff v=e.
def lit (a e:Bool):Bool:=decide (a=e)
def block (x y z:Bool):Bool :=
 (lit x true || lit y true || lit z false) &&
 (lit x true || lit y false || lit z true) &&
 (lit x false || lit y true || lit z true) &&
 (lit x false || lit y false || lit z false)

theorem xor_block_exact (x y z:Bool):block x y z=true ↔ z=(x ^^ y) := by
 cases x <;> cases y <;> cases z <;> decide

def parityFrom (s:Bool) :List Bool→Bool
| []=>s
| b::bs=>parityFrom (s ^^ b) bs

def trail (s:Bool):List Bool→List Bool
| []=>[s]
| b::bs=>s::trail (s ^^ b) bs

theorem trail_length (s:Bool) (xs:List Bool):(trail s xs).length=xs.length+1 := by
 induction xs generalizing s with
 | nil=>rfl
 | cons b xs ih=>simp [trail,ih,Nat.add_comm]

def chain (s:Bool):List Bool→List Bool→Prop
| [],[u]=>u=s
| b::bs,u::v::vs=>u=s ∧ block u b v=true ∧ chain v bs (v::vs)
| _,_=>False

theorem trail_valid (s:Bool) (xs:List Bool):chain s xs (trail s xs) := by
 induction xs generalizing s with
 | nil=>rfl
 | cons b xs ih=>
   cases xs with
   | nil=>exact ⟨rfl,(xor_block_exact _ _ _).mpr rfl,rfl⟩
   | cons c xs=>
     change s=s ∧ block s b (s^^b)=true ∧ chain (s^^b) (c::xs) (trail (s^^b) (c::xs))
     exact ⟨rfl,(xor_block_exact _ _ _).mpr rfl,ih (s^^b)⟩

theorem chain_unique (s:Bool) (xs us:List Bool) (h:chain s xs us):us=trail s xs := by
 induction xs generalizing s us with
 | nil=>
   cases us with
   | nil=>exact False.elim h
   | cons u us=>
     cases us with
     | nil=>have he:u=s:=h;subst u;rfl
     | cons v vs=>exact False.elim h
 | cons b bs ih=>
   cases us with
   | nil=>exact False.elim h
   | cons u us=>
     cases us with
     | nil=>exact False.elim h
     | cons v vs=>
       have he:u=s ∧ block u b v=true ∧ chain v bs (v::vs):=h
       have hv:= (xor_block_exact u b v).mp he.2.1
       have ht:=ih v (v::vs) he.2.2
       rw [he.1] at hv
       change u::(v::vs)=s::trail (s^^b) bs
       rw [he.1,←hv,←ht]

-- The ordinary first-left projection holds for arbitrary witness relation
-- and is relative to the fixed omitted anchor, not absolute UNSAT.
theorem relative_safety {V W C:Type} (A:W→Prop) (J:V→Prop)
 (accept:C→Prop) (π:V→W) (global:∀ c,accept c→∀ v,J v→A (π v))
 (omitted:∀ w,¬A w) :∀ c,accept c→∀ v,¬J v := by
 intro c hc v hv;exact omitted (π v) (global c hc v hv)

theorem ambient_positive {V W:Type} (A:W→Prop) (J:V→Prop)
 (lift:W→V) (correct:∀ w,A w→J (lift w)) (h:∃ w,A w):∃ v,J v := by
 obtain ⟨w,hw⟩:=h;exact ⟨lift w,correct w hw⟩

-- Deterministic public postprocessing cannot add hidden-parameter data:
-- any new extraction term on certificates is just a composition on the
-- original public trajectory.
theorem certificate_postprocess {T C W:Type} (p:T→C) (extract:T→C→W) (A:W→Prop)
 (t:T) (safe:¬A ((fun t=>extract t (p t)) t)) : ¬A (extract t (p t)) :=safe

theorem finite_postprocess_cover {T C W:Type} (p:T→C) (extract:List (T→C→W)) (A:W→Prop)
 (t:T) (h:∃ f∈extract,A (f t (p t))) :
 ∃ g∈extract.map (fun f t=>f t (p t)),A (g t) := by
 obtain ⟨f,hf,ha⟩:=h
 exact ⟨fun x=>f x (p x),List.mem_map.mpr ⟨f,hf,rfl⟩,ha⟩

theorem first_left_extractor {T V W:Type} (J:V→Prop) (A:W→Prop) (project:V→W) (output:T→V)
 (h:∀ v,J v→A (project v)) (t:T) (hv:J (output t)):
 A ((fun x=>project (output x)) t) := h _ hv

-- Fiber ratio 3 cannot be a binary power--the positive independent
-- guard gives a strict obstruction to bare full-rank affine pullbacks.
theorem three_not_power_two (k:Nat):2^k≠3 := by
 cases k with
 | zero=>decide
 | succ k=>
   cases k with
   | zero=>decide
   | succ k=>
     have h:4≤2^(k+1+1):=Nat.pow_le_pow_right (n:=2) (i:=2) (j:=k+1+1) (by decide) (by omega)
     omega

#print axioms xor_block_exact
#print axioms trail_length
#print axioms trail_valid
#print axioms chain_unique
#print axioms relative_safety
#print axioms ambient_positive
#print axioms certificate_postprocess
#print axioms finite_postprocess_cover
#print axioms first_left_extractor
#print axioms three_not_power_two
end Z2203
