import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
namespace ROOT3583
def gate (P : X → Prop) (zero : X) (p : Bool × X) : Prop :=
  if p.1 then P p.2 else p.2 = zero
def encode (P : X → Prop) (zero : X) :
  Option {x : X // P x} → {p : Bool × X // gate P zero p}
  | none => ⟨(false,zero), rfl⟩
  | some x => ⟨(true,x.val), x.property⟩
def decode (P : X → Prop) (zero : X)
    (p : {p : Bool × X // gate P zero p}) : Option {x : X // P x} :=
  if h : p.val.1 = true then some ⟨p.val.2, by simpa [gate,h] using p.property⟩ else none
theorem decode_encode (P : X → Prop) (zero : X) (o : Option {x:X // P x}) :
    decode P zero (encode P zero o) = o := by
  cases o <;> simp [encode,decode]
theorem encode_decode (P : X → Prop) (zero : X)
    (p : {p : Bool × X // gate P zero p}) :
    encode P zero (decode P zero p) = p := by
  obtain ⟨⟨z,a⟩,hp⟩ := p
  cases z
  · have he : a=zero := by simpa [gate] using hp
    subst a; rfl
  · apply Subtype.ext; rfl
def gateEquiv (P : X → Prop) (zero : X) :
    Option {x:X // P x} ≃ {p : Bool × X // gate P zero p} where
  toFun := encode P zero
  invFun := decode P zero
  left_inv := decode_encode P zero
  right_inv := encode_decode P zero
theorem card_gate (P : X → Prop) (zero : X)
    [Fintype {x:X // P x}] [Fintype {p : Bool × X // gate P zero p}] :
    Fintype.card {p : Bool × X // gate P zero p} =
    Fintype.card {x:X // P x}+1 := by
  rw [← Fintype.card_congr (gateEquiv P zero), Fintype.card_option]
abbrev Lit := Nat × Bool
abbrev CNF := List (List Lit)
def sat (a : Nat → Bool) (F : CNF) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, a l.1 = l.2
def gateCNF (k : Nat) (F : CNF) : CNF :=
  [[(k,true),(k,false)]] ++ F.map (fun c => (k,false)::c) ++
  (List.range k).map (fun i => [(k,true),(i,false)])
theorem gateCNF_true (a : Nat → Bool) (F : CNF) (k : Nat) (hz : a k=true) :
    sat a (gateCNF k F) ↔ sat a F := by
  constructor
  · intro h c hc
    have hm : (k,false)::c ∈ gateCNF k F := by
      simp [gateCNF,List.mem_map,hc]
    obtain ⟨l,hl,he⟩:=h _ hm
    rcases List.mem_cons.mp hl with hl|hl
    · subst l; simp [hz] at he
    · exact ⟨l,hl,he⟩
  · intro h c hc
    simp only [gateCNF,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range] at hc
    rcases hc with (rfl|⟨c',hc',rfl⟩)|⟨i,hi,rfl⟩
    · exact ⟨(k,true),by simp,hz⟩
    · obtain ⟨l,hl,he⟩:=h c' hc'
      exact ⟨l,by simp [hl],he⟩
    · exact ⟨(k,true),by simp,hz⟩
theorem gateCNF_false (a : Nat → Bool) (F : CNF) (k : Nat) (hz : a k=false) :
    sat a (gateCNF k F) ↔ ∀ i, i<k → a i=false := by
  constructor
  · intro h i hi
    have hm : [(k,true),(i,false)] ∈ gateCNF k F := by
      simp [gateCNF,List.mem_map,hi]
    obtain ⟨l,hl,he⟩:=h _ hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · simp [hz] at he
    · exact he
  · intro h c hc
    simp only [gateCNF,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range] at hc
    rcases hc with (rfl|⟨c',hc',rfl⟩)|⟨i,hi,rfl⟩
    · exact ⟨(k,false),by simp,hz⟩
    · exact ⟨(k,false),by simp,hz⟩
    · exact ⟨(i,false),by simp,h i hi⟩
theorem sat_branch_at_least_half (n:Nat) (hn:0<n) : n+1 ≤ 2*n := by omega
#print axioms decode_encode
#print axioms encode_decode
#print axioms card_gate
#print axioms gateCNF_true
#print axioms gateCNF_false
#print axioms sat_branch_at_least_half
end ROOT3583
