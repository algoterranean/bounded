import NativeERSound2537
namespace ATG.G2580
open NativeERSound2537

theorem same_self (c : Clause) : same c c=true := by
  have h : subset c c=true := List.all_eq_true.mpr
    (fun p hp => List.contains_iff_mem.mpr hp)
  simp [same,h]

theorem flip_flip (p : Lit) : flip (flip p)=p := by
  cases p with
  | mk i b => cases b <;> rfl

theorem unit_resolve (p : Lit) (cs : Clause) (hne : ∀ q∈cs, q≠p) :
    resolve (p::cs) [flip p] p=cs := by
  have hfilter : cs.filter (· != p)=cs := by
    induction cs with
    | nil => rfl
    | cons a cs ih =>
      have h1 : a≠p := hne a (by simp)
      have h2 : ∀ q∈cs, q≠p := fun q hq => hne q (by simp [hq])
      simp [h1,ih h2]
  simp [resolve,hfilter]

theorem res_step_exact {n : Nat} {db : List Clause} {i j : Nat} {p : Lit}
    {a b c : Clause} (hi : db[i]?=some a) (hj : db[j]?=some b)
    (hp : p∈a) (hq : flip p∈b)
    (he : resolve a b p=c) (hb : bounded n c=true) :
    step (n,db) (.resolution i j p c)=some (n,db++[c]) := by
  have hp' := List.contains_iff_mem.mpr hp
  have hq' := List.contains_iff_mem.mpr hq
  simp [step,hi,hj,hp,hq,he,same_self,hb]

/-- The exact actual occurrence-append rule for a parent clause
beginning with the false literal p and the complementary input unit. -/
theorem local_parent_resolve {n : Nat} {db : List Clause} {i j : Nat}
    (p : Lit) (tail : Clause)
    (hi : db[i]?=some (p::tail)) (hj : db[j]?=some [flip p])
    (hn : ∀ q∈tail, q≠p) (hb : bounded n tail=true) :
    step (n,db) (.resolution i j p tail)=some (n,db++[tail]) :=
  res_step_exact hi hj (by simp) (by simp) (unit_resolve _ _ hn) hb

theorem old_lookup {db : List Clause} {i : Nat} {c : Clause}
    (h : db[i]?=some c) (more : List Clause) :
    (db++more)[i]?=some c := by
  have hi : i<db.length := (List.getElem?_eq_some_iff.mp h).1
  rwa [List.getElem?_append_left hi]

theorem new_lookup (db : List Clause) (c : Clause) :
    (db++[c])[db.length]?=some c := by
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- Four original native resolution records: three preceding input units
cancel the false parent literals, then an opposite trial unit closes the
actual local clause. All references are occurrence indices. -/
def fourReceipt (nrows g i1 i2 i3 bad : Nat) (p1 p2 p3 out : Lit) :
    List Record :=
  [ .resolution g i1 (flip p1) [flip p2,flip p3,out],
    .resolution nrows i2 (flip p2) [flip p3,out],
    .resolution (nrows+1) i3 (flip p3) [out],
    .resolution (nrows+2) bad out [] ]

theorem fourReceipt_exact {n : Nat} {db : List Clause}
    {g i1 i2 i3 bad : Nat} {p1 p2 p3 out : Lit}
    (hg : db[g]?=some [flip p1,flip p2,flip p3,out])
    (h1 : db[i1]?=some [p1]) (h2 : db[i2]?=some [p2])
    (h3 : db[i3]?=some [p3]) (hb : db[bad]?=some [flip out])
    (distinct1 : ∀ q∈[flip p2,flip p3,out],q≠flip p1)
    (distinct2 : ∀ q∈[flip p3,out],q≠flip p2)
    (distinct3 : out≠flip p3)
    (bound1 : bounded n [flip p2,flip p3,out]=true)
    (bound2 : bounded n [flip p3,out]=true)
    (bound3 : bounded n [out]=true) :
    run (n,db) (fourReceipt db.length g i1 i2 i3 bad p1 p2 p3 out) =
      some (n,db++[[flip p2,flip p3,out],[flip p3,out],[out],[]]) := by
  let c1 : Clause := [flip p2,flip p3,out]
  let c2 : Clause := [flip p3,out]
  let c3 : Clause := [out]
  have s1 : step (n,db) (.resolution g i1 (flip p1) c1)=some (n,db++[c1]) :=
    local_parent_resolve (flip p1) c1 hg (by simpa [flip_flip] using h1) distinct1 bound1
  have s2 : step (n,db++[c1]) (.resolution db.length i2 (flip p2) c2)=
      some (n,(db++[c1])++[c2]) :=
    local_parent_resolve (flip p2) c2 (new_lookup db c1)
      (by simpa [flip_flip] using old_lookup h2 [c1]) distinct2 bound2
  have hi2 : ((db++[c1])++[c2])[db.length+1]?=some c2 := by
    have h := new_lookup (db++[c1]) c2
    simpa using h
  have s3 : step (n,(db++[c1])++[c2]) (.resolution (db.length+1) i3 (flip p3) c3)=
      some (n,((db++[c1])++[c2])++[c3]) := by
    apply local_parent_resolve (flip p3) c3 hi2
    · simpa [flip_flip] using old_lookup (old_lookup h3 [c1]) [c2]
    · simpa [c3] using distinct3
    · exact bound3
  have hi3 : (((db++[c1])++[c2])++[c3])[db.length+2]?=some c3 := by
    have h:=new_lookup ((db++[c1])++[c2]) c3
    simpa [Nat.add_assoc] using h
  have s4 : step (n,((db++[c1])++[c2])++[c3]) (.resolution (db.length+2) bad out [])=
      some (n,(((db++[c1])++[c2])++[c3])++[[]]) :=
    local_parent_resolve out [] hi3
      (old_lookup (old_lookup (old_lookup hb [c1]) [c2]) [c3])
      (by simp) (by simp [bounded])
  simp only [fourReceipt,run,c1,c2,c3] at s1 s2 s3 s4 ⊢
  rw [s1]
  simp only [Option.bind_some]
  rw [s2]
  simp only [Option.bind_some]
  rw [s3]
  simp only [Option.bind_some]
  rw [s4]
  simp [List.append_assoc]

#print axioms unit_resolve
#print axioms res_step_exact
#print axioms local_parent_resolve
#print axioms fourReceipt_exact
end ATG.G2580
