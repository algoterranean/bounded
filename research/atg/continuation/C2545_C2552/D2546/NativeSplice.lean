import NativeERSound2537
namespace NativeSplice2546
open NativeERSound2537

def Embed (a b : List Clause) (f : Nat→Nat) : Prop :=
  ∀ i c,a[i]?=some c → b[f i]?=some c

def NonExt : Record→Prop
  | .extension .. => False
  | _ => True

def relocate (f : Nat→Nat) : Record→Record
  | .resolution i j p c => .resolution (f i) (f j) p c
  | .weakening i c => .weakening (f i) c
  | r => r

/-- Actual imported native syntactic checker: a proof fragment using an
    existing common extension prologue can be relocated to a larger
    clause database with identical referenced clauses. -/
theorem step_relocate {n m : Nat} {a b : List Clause} {f : Nat→Nat}
    (hm:n≤m) (emb:Embed a b f) (r:Record) (hno:NonExt r)
    {c : Clause} (h:step (n,a) r=some (n,a++[c])) :
    step (m,b) (relocate f r)=some (m,b++[c]) := by
  cases r with
  | extension z x y => exact False.elim hno
  | tautology C =>
    simp [step] at h
    obtain ⟨⟨hb,ht⟩,he⟩:=h
    have heq:C=c := he
    subst C
    simp [step,relocate,bounded_mono hm hb,ht]
  | weakening i C =>
    cases hi:a[i]? with
    | none=> simp [step,hi] at h
    | some A =>
      simp [step,hi] at h
      obtain ⟨⟨hs,hb⟩,he⟩:=h
      have heq:C=c := he
      subst C
      simp [step,relocate,emb i A hi,hs,bounded_mono hm hb]
  | resolution i j p C =>
    cases hi:a[i]? with
    | none => simp [step,hi] at h
    | some A =>
      cases hj:a[j]? with
      | none=> simp [step,hi,hj] at h
      | some B =>
        simp [step,hi,hj] at h
        obtain ⟨⟨⟨⟨hp,hq⟩,hrs⟩,hb⟩,he⟩:=h
        have heq:C=c := he
        subst C
        simp [step,relocate,emb i A hi,emb j B hj,hp,hq,hrs,bounded_mono hm hb]

def extendMap (f:Nat→Nat) (oldlen newlen : Nat) (i:Nat) :=
  if i<oldlen then f i else newlen

theorem embed_append {a b : List Clause} {f : Nat→Nat}
    (emb : Embed a b f) (c : Clause) :
    Embed (a++[c]) (b++[c]) (extendMap f a.length b.length) := by
  intro i x hx
  by_cases hi:i<a.length
  · have ha:a[i]?=some x := by simpa [List.getElem?_append,hi] using hx
    have hb:=emb i x ha
    have hj:f i<b.length := List.getElem?_eq_some_iff.mp hb |>.choose
    simpa [extendMap,hi,List.getElem?_append,hj] using hb
  · have he:i=a.length := by
      have hlt: i<(a++[c]).length := List.getElem?_eq_some_iff.mp hx |>.choose
      simp at hlt
      omega
    subst i
    have hx':c=x := by simpa using hx
    subst x
    simp [extendMap]

theorem step_shape {n : Nat} {a : List Clause} {r : Record}
    (hno:NonExt r) {s : State} (h:step (n,a) r=some s) :
    ∃ c,s=(n,a++[c]) := by
  cases r with
  | extension z x y => exact False.elim hno
  | tautology C =>
    simp [step] at h
    exact ⟨C,h.2.symm⟩
  | weakening i C =>
    cases hi:a[i]? with
    | none => simp [step,hi] at h
    | some A =>
      simp [step,hi] at h
      exact ⟨C,h.2.symm⟩
  | resolution i j p C =>
    cases hi:a[i]? with
    | none => simp [step,hi] at h
    | some A =>
      cases hj:a[j]? with
      | none => simp [step,hi,hj] at h
      | some B =>
        simp [step,hi,hj] at h
        exact ⟨C,h.2.symm⟩

def relocateAll (f:Nat→Nat) (i j:Nat) : List Record→List Record
  | []=>[]
  | r::rs=>relocate f r::relocateAll (extendMap f i j) (i+1) (j+1) rs

theorem run_relocate {n m:Nat} {a b:List Clause} {f:Nat→Nat}
    (hm:n≤m) (emb:Embed a b f) (rs:List Record)
    (hno:∀ r∈rs,NonExt r) {s:State} (h:run (n,a) rs=some s) :
    ∃ tail,s=(n,a++tail) ∧
      run (m,b) (relocateAll f a.length b.length rs)=some (m,b++tail) := by
  induction rs generalizing a b f s with
  | nil =>
    simp [run] at h
    exact ⟨[],by simpa using h.symm,by simp [run,relocateAll]⟩
  | cons r rs ih =>
    cases hr:step (n,a) r with
    | none => simp [run,hr] at h
    | some st =>
      have hn:=hno r (by simp)
      obtain ⟨c,rfl⟩ := step_shape hn hr
      have hnew:=step_relocate hm emb r hn hr
      have hnext:run (n,a++[c]) rs=some s := by simpa [run,hr] using h
      obtain ⟨tail,hs,ht⟩ := ih (embed_append emb c)
        (fun q hq=>hno q (by simp [hq])) hnext
      refine ⟨c::tail,by simpa using hs,?_⟩
      simpa [relocateAll,run,hnew,List.length_append,List.append_assoc] using ht

#print axioms step_shape
#print axioms run_relocate
#print axioms step_relocate
#print axioms embed_append
end NativeSplice2546
