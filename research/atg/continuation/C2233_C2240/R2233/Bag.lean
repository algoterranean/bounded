import Std
namespace R2233

def matchBits : List Bool→List Bool→Bool
| [],[]=>true
| a::as,b::bs=>(a==b) && matchBits as bs
| _,_=>false

theorem match_correct (xs ys:List Bool):matchBits xs ys=true ↔ xs=ys:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp [matchBits]
  | cons a xs ih=>
    cases ys with
    | nil=>simp [matchBits]
    | cons b ys=>simp [matchBits,ih,List.cons.injEq]

theorem match_self (xs:List Bool):matchBits xs xs=true:=(match_correct xs xs).mpr rfl

-- An actual violated local polynomial (represented by its exact Boolean
-- value) multiplied by a matching indicator equals that indicator.
theorem bad_generator_indicator (P:List Bool→Bool)(bad x:List Bool)
    (h:P bad=true): (P x && matchBits bad x)=matchBits bad x:=by
  cases hx:matchBits bad x
  · simp
  · have eq:bad=x:=(match_correct bad x).mp hx
    rw [←eq,h];rfl

-- Extend an excluded child separator assignment to the current full bag.
-- The ordering concatenates separator coordinates then other bag coordinates.
theorem match_concat (a b x y:List Bool)(h:a.length=x.length):
    matchBits (a++b) (x++y)=(matchBits a x && matchBits b y):=by
  induction a generalizing x with
  | nil=>
    have hx:x=[]:=List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst x;simp [matchBits]
  | cons z zs ih=>
    cases x with
    | nil=>simp at h
    | cons t ts=>
      have hl:zs.length=ts.length:=by simpa using h
      simp only [List.cons_append,matchBits,ih ts hl,Bool.and_assoc]

def binaryWords : Nat→List (List Bool)
| 0=>[[]]
| n+1=>(binaryWords n).map (false::·)++(binaryWords n).map (true::·)

def xorList : List Bool→Bool
| []=>false
| a::as=>a ^^ xorList as

theorem xor_append (a b:List Bool):xorList (a++b)=(xorList a ^^ xorList b):=by
  induction a with
  | nil=>simp [xorList]
  | cons z zs ih=>
    simp only [List.cons_append,xorList,ih,Bool.xor_assoc]

theorem xor_const_false {A:Type}(xs:List A):xorList (xs.map (fun _=>false))=false:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [xorList,ih]

theorem xor_map_gate {A:Type}(xs:List A)(b:Bool)(f:A→Bool):
    xorList (xs.map (fun x=>b && f x))=(b && xorList (xs.map f)):=by
  cases b
  · simp [xor_const_false]
  · simp

-- Every Boolean extension has one matching assignment in the full
-- enumeration. XOR of all extension indicators is the constant 1.
theorem all_extension_sum (n:Nat)(x:List Bool)(h:x.length=n):
    xorList ((binaryWords n).map (fun a=>matchBits a x))=true:=by
  induction n generalizing x with
  | zero=>
    have hx:x=[]:=List.length_eq_zero_iff.mp h
    subst x;rfl
  | succ n ih=>
    cases x with
    | nil=>simp at h
    | cons b bs=>
      have hl:bs.length=n:=by simpa using h
      simp only [binaryWords,List.map_append,List.map_map,Function.comp_def,
        matchBits,xor_append]
      rw [xor_map_gate,xor_map_gate,ih bs hl]
      cases b <;> decide

-- Eliminating all child-private bag coordinates by summing bad full-cell
-- indicators gives exactly the excluded separator cell indicator.
theorem eliminate_private (n:Nat)(a x y:List Bool)(h:a.length=x.length)
    (hy:y.length=n):
    xorList ((binaryWords n).map (fun b=>matchBits (a++b) (x++y)))=matchBits a x:=by
  have he:(binaryWords n).map (fun b=>matchBits (a++b) (x++y))=
      (binaryWords n).map (fun b=>matchBits a x && matchBits b y):=by
    congr 1
    funext b
    exact match_concat a b x y h
  rw [he,xor_map_gate,all_extension_sum n y hy]
  cases matchBits a x <;> decide

-- Compatibility of independent children on their common fixed separator
-- implies a jointly admissible completion, without an oracle for counting.
theorem combine_private {S A B:Type}(s:S)(P:S→A→Prop)(Q:S→B→Prop)
    (ha:∃ a,P s a)(hb:∃ b,Q s b):∃ a b,P s a ∧ Q s b:=by
  obtain ⟨a,hA⟩:=ha
  obtain ⟨b,hB⟩:=hb
  exact ⟨a,b,hA,hB⟩

#print axioms match_correct
#print axioms bad_generator_indicator
#print axioms match_concat
#print axioms xor_append
#print axioms xor_const_false
#print axioms xor_map_gate
#print axioms all_extension_sum
#print axioms eliminate_private
#print axioms combine_private
end R2233
