import Periodic2684
namespace ATG.G2684

def addLists : List Nat→List Nat→List Nat
  | [],ys => ys
  | xs,[] => xs
  | x::xs,y::ys => (x+y)::addLists xs ys

theorem pack_addLists (B:Nat) (xs ys:List Nat) :
    pack B (addLists xs ys)=pack B xs+pack B ys := by
  induction xs generalizing ys with
  | nil => simp [addLists,pack]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addLists,pack]
    | cons y ys =>
      simp only [addLists,pack,ih,Nat.mul_add]
      ac_rfl

theorem pack_scale (B c:Nat) (xs:List Nat) :
    pack B (xs.map (fun a=>c*a))=c*pack B xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [pack,List.map_cons,ih,Nat.mul_add]
    ac_rfl

def rep (B K:Nat) := pack B (List.replicate K 1)

def counts (L:Nat):Nat→List Nat
  | 0 => []
  | K+1 => addLists (List.replicate L 1) (0::counts L K)

theorem conv_product (B K L:Nat) : pack B (counts L K)=rep B K*rep B L := by
  induction K with
  | zero => simp [counts,rep,pack]
  | succ K ih =>
    rw [counts,pack_addLists]
    simp only [pack,Nat.zero_add,ih]
    change rep B L+B*(rep B K*rep B L)=_
    simp only [rep,List.replicate_succ,pack,Nat.add_mul,Nat.one_mul]
    ac_rfl

/-- Exact raw columns of the product of two repeated blocks. No carrying
or modular reduction is assumed in the identity. -/
def rawColumns (lo hi K L:Nat) : List Nat :=
  addLists ((counts L K).map (fun c=>lo*c)) (0::(counts L K).map (fun c=>hi*c))

theorem raw_product (B U V K L:Nat) (hB:0<B) :
    pack B (rawColumns ((U*V)%B) ((U*V)/B) K L)
      = (U*rep B K)*(V*rep B L) := by
  rw [rawColumns,pack_addLists,pack_scale]
  simp only [pack,Nat.zero_add,pack_scale,conv_product]
  have he:(U*V)=U*V%B+B*(U*V/B):=(Nat.mod_add_div (U*V) B).symm
  calc
    U*V%B*(rep B K*rep B L)+B*(U*V/B*(rep B K*rep B L))
        =(U*V%B+B*(U*V/B))*(rep B K*rep B L):=by
          rw [Nat.add_mul,Nat.mul_assoc B]
    _=(U*rep B K)*(V*rep B L):=by rw [←he];ac_rfl

theorem addLists_bound (xs ys:List Nat) (a b:Nat)
    (hx:∀ d∈xs,d≤a) (hy:∀ d∈ys,d≤b) :
    ∀ d∈addLists xs ys,d≤a+b := by
  induction xs generalizing ys with
  | nil =>
    intro d hd; have :=hy d hd;omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      intro d hd; have h:=hx d (by simpa [addLists] using hd)
      omega
    | cons y ys =>
      intro d hd
      simp only [addLists,List.mem_cons] at hd
      rcases hd with rfl|hd
      · have h1:=hx x (by simp)
        have h2:=hy y (by simp)
        omega
      · exact ih ys (fun e he=>hx e (by simp [he]))
          (fun e he=>hy e (by simp [he])) d hd

theorem counts_bound (K L:Nat) : ∀ d∈counts L K,d≤K := by
  induction K with
  | zero => simp [counts]
  | succ K ih =>
    have h1:∀ d∈List.replicate L 1,d≤1:=by
      intro d hd
      have he := (List.mem_replicate.mp hd).2
      omega
    have h2:∀ d∈0::counts L K,d≤K:=by
      intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · omega
      · exact ih d hd
    intro d hd
    have he:=addLists_bound _ _ 1 K h1 h2 d hd
    omega

theorem raw_bound (B U V K L:Nat) (hb:0<B)
    (hu:U<B) (hv:V<B) :
    ∀ d∈rawColumns ((U*V)%B) ((U*V)/B) K L,d≤(K+K)*(B-1) := by
  have hlo:(U*V)%B≤B-1:=by have :=Nat.mod_lt (U*V) hb;omega
  have hmul:U*V<B*B := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left U (Nat.le_of_lt hv)) (Nat.mul_lt_mul_of_pos_right hu hb)
  have hhi:(U*V)/B≤B-1:=by
    have h':(U*V)/B<B:=(Nat.div_lt_iff_lt_mul hb).mpr hmul
    omega
  have h1:∀ d∈(counts L K).map (fun c=> (U*V%B)*c),d≤K*(B-1):=by
    intro d hd
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hd
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (counts_bound K L a ha) hlo
  have h2:∀ d∈0::(counts L K).map (fun c=>(U*V/B)*c),d≤K*(B-1):=by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · omega
    · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hd
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (counts_bound K L a ha) hhi
  intro d hd
  have he:=addLists_bound _ _ _ _ h1 h2 d hd
  rwa [←Nat.add_mul] at he

#print axioms addLists_bound
#print axioms counts_bound
#print axioms raw_bound
#print axioms pack_addLists
#print axioms pack_scale
#print axioms conv_product
#print axioms raw_product
end ATG.G2684
