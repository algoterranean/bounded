import Bucket2721
namespace R2721
variable {S L : Type} [DecidableEq L]
abbrev Stage (S L : Type) := (S→L) × (S→Bool)

/-- An actually recognized prefix bucket: earlier selected labels match and
earlier errors are false. The final label matches, but final error remains
untested. Thus recognition cannot query the hard target bit. -/
inductive Frontier (ls : List L) : List (Stage S L)→List S→List S→Stage S L→L→Prop where
  | stop (stage : Stage S L) (stages : List (Stage S L)) (s : List S) (l : L) :
      l∈ls → Frontier ls (stage::stages) s (bucket s stage.1 l) stage l
  | next (stage : Stage S L) (stages : List (Stage S L)) (s : List S) (l : L) (B : List S)
      (last : Stage S L) (ll : L) :
      l∈ls → Frontier ls stages ((bucket s stage.1 l).filter (fun x=>!stage.2 x)) B last ll →
      Frontier ls (stage::stages) s B last ll

theorem frontier_subset (ls : List L) (stages : List (Stage S L)) (s B : List S) (last : Stage S L) (l : L)
    (h : Frontier ls stages s B last l) :
    ∀ x∈B,x∈s ∧ last.1 x=l := by
  induction h with
  | stop stage stages s l hl =>
    intro x hx
    obtain ⟨hs,he⟩ := List.mem_filter.mp hx
    exact ⟨hs,by simpa using he⟩
  | next stage stages s l B last ll hl hf ih =>
    intro x hx
    obtain ⟨hr,he⟩ := ih x hx
    exact ⟨(List.mem_filter.mp (List.mem_filter.mp hr).1).1,he⟩

theorem frontier_exists (ls : List L) (stages : List (Stage S L)) (s : List S)
    (hne : s≠[]) (labels : ∀ t∈stages,∀ x∈s,t.1 x∈ls)
    (wins : ∀ x∈s,∃ t∈stages,t.2 x=true) :
    ∃ B last l, Frontier ls stages s B last l ∧ B≠[] ∧
      2*B.length≤3*yesCount B last.2 ∧
      s.length≤(3*ls.length)^stages.length*B.length := by
  induction stages generalizing s with
  | nil =>
    cases s with
    | nil => contradiction
    | cons x xs => obtain ⟨t,ht,_⟩ := wins x (by simp); simp at ht
  | cons t ts ih =>
    obtain ⟨l,hl,hcap⟩ := select_bucket s ls t.1 hne (labels t (by simp))
    let B := bucket s t.1 l
    have hb : B≠[] := by intro he; simp [B,he] at hcap; cases s <;> simp_all
    have hspos : 0<s.length := by cases s <;> simp_all
    have hlpos : 0<ls.length := by cases ls <;> simp_all
    by_cases hf : 2*B.length≤3*yesCount B t.2
    · refine ⟨B,t,l,.stop t ts s l hl,hb,hf,?_⟩
      have hd : ls.length≤(3*ls.length)^(ts.length+1) := by
        rw [Nat.pow_succ]
        have hp : 0<(3*ls.length)^ts.length := Nat.pow_pos (by omega)
        have hx := Nat.mul_le_mul_right (3*ls.length) hp
        simp at hx
        omega
      exact Nat.le_trans hcap (Nat.mul_le_mul_right B.length hd)
    · let R := B.filter (fun x=>!t.2 x)
      have hr : B.length<3*R.length := survive_third B t.2 (by omega)
      have hR : R≠[] := by intro h; rw [h] at hr; simp at hr
      have hmem : ∀ x∈R,x∈s := fun x hx => (List.mem_filter.mp (List.mem_filter.mp hx).1).1
      have hlabel : ∀ u∈ts,∀ x∈R,u.1 x∈ls := fun u hu x hx => labels u (by simp [hu]) x (hmem x hx)
      have hwin : ∀ x∈R,∃ u∈ts,u.2 x=true := by
        intro x hx
        obtain ⟨u,hu,he⟩ := wins x (hmem x hx)
        rcases List.mem_cons.mp hu with rfl|hu
        · have hh := (List.mem_filter.mp hx).2
          simp [he] at hh
        · exact ⟨u,hu,he⟩
      obtain ⟨K,last,ll,hf,hne,hbias,hK⟩ := ih R hR hlabel hwin
      refine ⟨K,last,ll,.next t ts s l K last ll hl hf,hne,hbias,?_⟩
      have h1 : s.length≤ls.length*(3*R.length) := Nat.le_trans hcap (Nat.mul_le_mul_left _ (Nat.le_of_lt hr))
      have h2 := Nat.mul_le_mul_left (3*ls.length) hK
      calc
        s.length ≤ ls.length*(3*R.length) := h1
        _ = (3*ls.length)*R.length := by rw [Nat.mul_left_comm ls.length 3, ←Nat.mul_assoc]
        _ ≤ (3*ls.length)*((3*ls.length)^ts.length*K.length) := h2
        _ = (3*ls.length)^(t::ts).length*K.length := by simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm]

#print axioms frontier_subset
#print axioms frontier_exists
end R2721
