import L2174Base
namespace L2174
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVBaseAxioms

def v0 {n : Nat} : Term (n+1) := .var 0
def e0 : Term 2 := .var 1
def u0 : Term 2 := .var 0

def qf {n : Nat} (q : Code 5) (e u f w z : Term n) : Form n :=
  .eq (.app q ![e,u,f,w,z]) one
def ap1 {n : Nat} (k : Code 1) (f : Term n) : Term n := .app k ![f]
def ap2 {n : Nat} (c : Code 2) (f w : Term n) : Term n := .app c ![f,w]
def ap5 {n : Nat} (R : Code 5) (e u f w z : Term n) : Term n := .app R ![e,u,f,w,z]

def extendReply {n m : Nat} (s : Sub n m) (r : Term (m+1)) : Sub (n+1) (m+1) :=
  Fin.cases r (fun i => weaken (s i))

theorem subst_weaken_extend : {n m : Nat} → (s : Sub n m) → (r : Term (m+1)) →
    (t : Term n) → substTerm (extendReply s r) (weaken t) = weaken (substTerm s t)
  | _,_,s,r,.var i => rfl
  | _,_,s,r,.app f ts => by
    unfold weaken renameTerm substTerm
    congr 1
    funext i
    exact subst_weaken_extend s r (ts i)

theorem map_cases {n : Nat} {A B : Type} (f : A → B) (a : A) (as : Fin n → A) :
    (fun j => f (Fin.cases a as j)) = Fin.cases (f a) (fun j => f (as j)) := by
  funext j
  cases j using Fin.cases <;> rfl
theorem map_empty {A B : Type} (f : A → B) :
    (fun j : Fin 0 => f (Fin.elim0 j)) = Fin.elim0 := by
  funext j
  exact Fin.elim0 j
theorem subst_one {n m : Nat} (s : Sub n m) : substTerm s one = (one : Term m) := by
  simp [one,succ,z,substTerm,map_empty]
theorem subst_q {n m : Nat} (s : Sub n m) (q : Code 5) (e u f w z : Term n) :
    subst s (qf q e u f w z) =
      qf q (substTerm s e) (substTerm s u) (substTerm s f)
        (substTerm s w) (substTerm s z) := by
  simp [qf,subst,substTerm,map_cases,map_empty,subst_one]

def startSub (E : Code 1) (U : Code 2) : Sub 2 2 :=
  ![ap2 U e0 u0, ap1 E e0]

-- Chronological terms: each next query has exactly the variables from
-- previously supplied reply terms, hence no future reply dependency.
inductive Script : Nat → Nat → Type
  | nil {n : Nat} : Script n 0
  | cons {n r : Nat} (f w : Term n) (tail : Script (n+1) r) : Script n (r+1)

def compile {n m r : Nat} (K : Code 1) (c : Code 2) (R : Code 5)
    (e u : Term m) (s : Sub n m) : Script n r → Script m r
  | .nil => .nil
  | .cons f w tail =>
    let F := substTerm s f
    let W := substTerm s w
    let Z := ap5 R (weaken e) (weaken u) (weaken F) (weaken W) v0
    .cons (ap1 K F) (ap2 c F W)
      (compile K c R (weaken e) (weaken u) (extendReply s Z) tail)

def compileOriginal {r : Nat} (K E : Code 1) (c U : Code 2) (R : Code 5)
    (W : Script 2 r) : Script 2 r :=
  compile K c R e0 u0 (startSub E U) W

-- Exact local source substitution when a canonical response is supplied.
-- In a context with original older candidate terms eOld/uOld and a
-- simultaneous prefix substitution, the next chronological original
-- response is replaced by R on the raw query, not by a dummy record.
theorem stage_subst {n m : Nat} (q : Code 5) (R : Code 5)
    (e u : Term m) (s : Sub n m) (eo uo f w : Term n) :
    let F := substTerm s f
    let W := substTerm s w
    let Z := ap5 R (weaken e) (weaken u) (weaken F) (weaken W) v0
    subst (extendReply s Z)
      (qf q (weaken eo) (weaken uo) (weaken f) (weaken w) v0) =
    qf q (weaken (substTerm s eo)) (weaken (substTerm s uo))
      (weaken F) (weaken W) Z := by
  dsimp only
  rw [subst_q]
  simp only [subst_weaken_extend]
  rfl

def transferFormula {n : Nat} (q : Code 5) (K E : Code 1)
    (c U : Code 2) (R : Code 5) (e u f w z : Term n) : Form n :=
  .imp (qf q e u (ap1 K f) (ap2 c f w) z)
    (qf q (ap1 E e) (ap2 U e u) f w (ap5 R e u f w z))

theorem transport_instance {n : Nat} (q : Code 5) (K E : Code 1)
    (c U : Code 2) (R : Code 5)
    (ht : Derives [] (transferFormula q K E c U R
      (.var (4 : Fin 5)) (.var (3 : Fin 5)) (.var (2 : Fin 5))
      (.var (1 : Fin 5)) (.var (0 : Fin 5))))
    (e u f w z : Term n) :
    Derives [] (transferFormula q K E c U R e u f w z) := by
  have h := Derives.sub (![z,w,f,u,e] : Sub 5 n) ht
  simpa [transferFormula,subst,subst_q,ap1,ap2,ap5,substTerm,map_cases,map_empty] using h

def chain {n : Nat} : List (Form n) → Form n
  | [] => .imp .falsum .falsum
  | p::ps => .and p (chain ps)

theorem chain_member {n : Nat} {Γ : List (Form n)} (ps : List (Form n)) (p : Form n)
    (hm : p ∈ ps) (h : Derives Γ (chain ps)) : Derives Γ p := by
  induction ps with
  | nil => simp at hm
  | cons a ps ih =>
    simp [chain] at h
    cases List.mem_cons.mp hm with
    | inl he => subst p; exact Derives.andL h
    | inr ht => exact ih ht (Derives.andR h)

theorem chain_build {n : Nat} {Γ : List (Form n)} (ps : List (Form n))
    (hp : ∀ p ∈ ps, Derives Γ p) : Derives Γ (chain ps) := by
  induction ps with
  | nil =>
    exact Derives.impI (Derives.hyp (by simp))
  | cons a ps ih =>
    exact Derives.andI (hp a (by simp)) (ih (by intro p h; exact hp p (by simp [h])))

theorem chain_subst {n m : Nat} (s : Sub n m) (ps : List (Form n)) :
    subst s (chain ps) = chain (ps.map (subst s)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [chain,subst,ih]

-- Actual object proof transfer for a Herbrand refutation conjunction.
-- With any source substitution and paired per-query transport proofs,
-- passing ALL canonical packets entails passing ALL substituted wrapper
-- packets, contradicting the original derivation. No semantic ax rule.
theorem proof_transport {n m : Nat} {Γ : List (Form n)} (s : Sub n m)
    (original : List (Form n)) (canonical : List (Form m))
    (h : Derives Γ (.not (chain original)))
    (lift : ∀ p ∈ original, Derives
      ((chain canonical)::Γ.map (subst s)) (subst s p)) :
    Derives (Γ.map (subst s)) (.not (chain canonical)) := by
  apply Derives.notI
  have hs := Derives.sub s h
  change Derives (Γ.map (subst s)) (.not (subst s (chain original))) at hs
  have hh0 : Derives (Γ.map (subst s)) (.not (chain (original.map (subst s)))) := by
    simpa [chain_subst] using hs
  have hh : Derives ((chain canonical)::Γ.map (subst s))
      (.not (chain (original.map (subst s)))) :=
    Derives.weak (by intro p hp; exact List.mem_cons_of_mem _ hp) hh0
  apply Derives.notE hh
  apply chain_build
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact lift q hq

-- A convenient version of the premise from local transport implications
-- paired with the corresponding canonical response conjunct.
theorem member_transport {n : Nat} {Γ : List (Form n)}
    (canonical : List (Form n)) (cq oq : Form n)
    (hm : cq ∈ canonical) (ht : Derives Γ (.imp cq oq)) :
    Derives ((chain canonical)::Γ) oq := by
  have hc : Derives ((chain canonical)::Γ) (chain canonical) := Derives.hyp (by simp)
  have hi : Derives ((chain canonical)::Γ) (.imp cq oq) :=
    Derives.weak (by intro p hp; simp [hp]) ht
  exact Derives.impE hi (chain_member canonical cq hm hc)

structure Instantiated (n : Nat) where
  f : Term n
  w : Term n
  z : Term n

def canonicalQ {n : Nat} (q : Code 5) (K : Code 1) (c : Code 2)
    (e u : Term n) (x : Instantiated n) : Form n :=
  qf q e u (ap1 K x.f) (ap2 c x.f x.w) x.z

def wrapperQ {n : Nat} (q : Code 5) (E : Code 1) (U : Code 2) (R : Code 5)
    (e u : Term n) (x : Instantiated n) : Form n :=
  qf q (ap1 E e) (ap2 U e u) x.f x.w (ap5 R e u x.f x.w x.z)

-- Once the syntactic source-substitution list equality has been checked,
-- no additional per-query proof premise beyond ONE actual open uniform
-- transport theorem is needed. All canonical response conjuncts are used.
theorem full_source_transport {n m : Nat} {Γ : List (Form n)}
    (q : Code 5) (K E : Code 1) (c U : Code 2) (R : Code 5)
    (ht : Derives [] (transferFormula q K E c U R
      (.var (4 : Fin 5)) (.var (3 : Fin 5)) (.var (2 : Fin 5))
      (.var (1 : Fin 5)) (.var (0 : Fin 5))))
    (s : Sub n m) (e u : Term m) (orig : List (Form n)) (xs : List (Instantiated m))
    (h : Derives Γ (.not (chain orig)))
    (checked : orig.map (subst s) = xs.map (wrapperQ q E U R e u)) :
    Derives (Γ.map (subst s)) (.not (chain (xs.map (canonicalQ q K c e u)))) := by
  apply proof_transport s orig (xs.map (canonicalQ q K c e u)) h
  intro p hp
  have hm : subst s p ∈ xs.map (wrapperQ q E U R e u) := by
    rw [← checked]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
  rw [← he]
  have ht0 : Derives (Γ.map (subst s))
      (.imp (canonicalQ q K c e u x) (wrapperQ q E U R e u x)) := by
    exact Derives.weak (by simp) (transport_instance q K E c U R ht e u x.f x.w x.z)
  exact member_transport (xs.map (canonicalQ q K c e u))
    (canonicalQ q K c e u x) (wrapperQ q E U R e u x)
    (List.mem_map.mpr ⟨x,hx,rfl⟩) ht0

#print axioms subst_weaken_extend
#print axioms stage_subst
#print axioms transport_instance
#print axioms chain_member
#print axioms chain_build
#print axioms chain_subst
#print axioms proof_transport
#print axioms member_transport
#print axioms full_source_transport
end L2174
