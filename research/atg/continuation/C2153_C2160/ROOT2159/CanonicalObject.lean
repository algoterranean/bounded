import BinaryPVProof

namespace ROOT2159
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVBaseAxioms

def v0 {n : Nat} : Term (n+1) := .var 0
def v1 {n : Nat} : Term (n+2) := .var (Fin.succ 0)
def v2 {n : Nat} : Term (n+3) := .var (Fin.succ (Fin.succ 0))
def v3 {n : Nat} : Term (n+4) := .var (Fin.succ (Fin.succ (Fin.succ 0)))
def v4 {n : Nat} : Term (n+5) := .var (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))

def qf {n : Nat} (q : Code 5) (e u f w z : Term n) : Form n :=
  .eq (.app q ![e,u,f,w,z]) one
inductive CanonGuard where
  | test (f : Code 1)
  | fixed (k : Code 1)

def canf {n : Nat} (can : CanonGuard) (f : Term n) : Form n :=
  match can with
  | .test c => .eq (.app c ![f]) one
  | .fixed k => .eq (.app k ![f]) f
def kf {n : Nat} (k : Code 1) (f : Term n) : Term n := .app k ![f]
def cf {n : Nat} (c : Code 2) (f w : Term n) : Term n := .app c ![f,w]
def ef {n : Nat} (E : Code 1) (e : Term n) : Term n := .app E ![e]
def uf {n : Nat} (U : Code 2) (e u : Term n) : Term n := .app U ![e,u]
def rf {n : Nat} (R : Code 5) (e u f w z : Term n) : Term n :=
  .app R ![e,u,f,w,z]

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

theorem rename_one {n m : Nat} (s : Fin n → Fin m) : renameTerm s one = (one : Term m) := by
  simp [one,succ,z,renameTerm,map_empty]

def response {n : Nat} (q : Code 5) (e u f w : Term n) : Form n :=
  .some (qf q (weaken e) (weaken u) (weaken f) (weaken w) (v0))
def every {n : Nat} (q : Code 5) (e u : Term n) : Form n :=
  .all (.all (response q (weaken (weaken e)) (weaken (weaken u)) (v1) (v0)))
def everyCan {n : Nat} (q : Code 5) (can : CanonGuard) (e u : Term n) : Form n :=
  .all (.all (.imp (canf can (v1))
    (response q (weaken (weaken e)) (weaken (weaken u)) (v1) (v0))))
def D {n : Nat} (q : Code 5) : Form n := .some (.some (every q (v1) (v0)))
def Dcan {n : Nat} (q : Code 5) (can : CanonGuard) : Form n :=
  .some (.some (everyCan q can (v1) (v0)))

theorem subst_lift : {n m : Nat} → (s : Sub n m) → (t : Term n) →
    substTerm (liftSub s) (weaken t) = weaken (substTerm s t)
  | _,_,_,.var _ => rfl
  | _,_,s,.app f ts => by
    unfold weaken renameTerm substTerm
    congr 1
    funext j
    exact subst_lift s (ts j)

theorem subst_plug : {n : Nat} → (a t : Term n) →
    substTerm (plug a) (weaken t) = t
  | _,_,.var _ => rfl
  | _,a,.app f ts => by
    unfold weaken renameTerm substTerm
    congr 1
    funext j
    exact subst_plug a (ts j)

theorem subst_shift : {n : Nat} → (t : Term n) →
    substTerm (shiftSub n) t = weaken t
  | _,.var _ => rfl
  | _,.app f ts => by
    unfold weaken renameTerm substTerm
    congr 1
    funext j
    exact subst_shift (ts j)

@[simp] theorem sq {n m : Nat} (s : Sub n m) (q : Code 5) (e u f w z : Term n) :
    subst s (qf q e u f w z) =
      qf q (substTerm s e) (substTerm s u) (substTerm s f) (substTerm s w) (substTerm s z) := by
  simp [qf,subst,substTerm,map_cases,map_empty,subst_one]
@[simp] theorem sca {n m : Nat} (s : Sub n m) (can : CanonGuard) (f : Term n) :
    subst s (canf can f)=canf can (substTerm s f) := by
  cases can <;> simp [canf,subst,substTerm,map_cases,map_empty,subst_one]
@[simp] theorem sk {n m : Nat} (s : Sub n m) (k : Code 1) (f : Term n) :
    substTerm s (kf k f)=kf k (substTerm s f) := by
  simp [kf,substTerm,map_cases,map_empty]
@[simp] theorem sc {n m : Nat} (s : Sub n m) (c : Code 2) (f w : Term n) :
    substTerm s (cf c f w)=cf c (substTerm s f) (substTerm s w) := by
  simp [cf,substTerm,map_cases,map_empty]
@[simp] theorem se {n m : Nat} (s : Sub n m) (E : Code 1) (e : Term n) :
    substTerm s (ef E e)=ef E (substTerm s e) := by
  simp [ef,substTerm,map_cases,map_empty]
@[simp] theorem su {n m : Nat} (s : Sub n m) (U : Code 2) (e u : Term n) :
    substTerm s (uf U e u)=uf U (substTerm s e) (substTerm s u) := by
  simp [uf,substTerm,map_cases,map_empty]
@[simp] theorem sr {n m : Nat} (s : Sub n m) (R : Code 5) (e u f w z : Term n) :
    substTerm s (rf R e u f w z)=rf R (substTerm s e) (substTerm s u) (substTerm s f) (substTerm s w) (substTerm s z) := by
  simp [rf,substTerm,map_cases,map_empty]

@[simp] theorem sresponse {n m : Nat} (s : Sub n m) (q : Code 5) (e u f w : Term n) :
    subst s (response q e u f w)=response q (substTerm s e) (substTerm s u) (substTerm s f) (substTerm s w) := by
  simp only [response,subst,sq,subst_lift]
  rfl

@[simp] theorem severy {n m : Nat} (s : Sub n m) (q : Code 5) (e u : Term n) :
    subst s (every q e u)=every q (substTerm s e) (substTerm s u) := by
  simp only [every,subst,sresponse,subst_lift]
  rfl
@[simp] theorem severyCan {n m : Nat} (s : Sub n m) (q : Code 5) (can : CanonGuard) (e u : Term n) :
    subst s (everyCan q can e u)=everyCan q can (substTerm s e) (substTerm s u) := by
  simp only [everyCan,subst,sresponse,sca,subst_lift]
  rfl
@[simp] theorem sD {n m : Nat} (s : Sub n m) (q : Code 5) :
    subst s (D q : Form n)=(D q : Form m) := by
  simp only [D,subst,severy]
  rfl
@[simp] theorem sDcan {n m : Nat} (s : Sub n m) (q : Code 5) (can : CanonGuard) :
    subst s (Dcan q can : Form n)=(Dcan q can : Form m) := by
  simp only [Dcan,subst,severyCan]
  rfl

@[simp] theorem wv0 {n : Nat} : weaken (@v0 n) = @v1 n := rfl
@[simp] theorem wv1 {n : Nat} : weaken (@v1 n) = @v2 n := rfl
@[simp] theorem wv2 {n : Nat} : weaken (@v2 n) = @v3 n := rfl
@[simp] theorem wv3 {n : Nat} : weaken (@v3 n) = @v4 n := rfl
@[simp] theorem wef {n : Nat} (e : Term n) (E : Code 1) :
    weaken (ef E e)=ef E (weaken e) := by
  simp [ef,weaken,renameTerm,map_cases,map_empty]
@[simp] theorem wuf {n : Nat} (e u : Term n) (U : Code 2) :
    weaken (uf U e u)=uf U (weaken e) (weaken u) := by
  simp [uf,weaken,renameTerm,map_cases,map_empty]
@[simp] theorem wkf {n : Nat} (f : Term n) (k : Code 1) :
    weaken (kf k f)=kf k (weaken f) := by
  simp [kf,weaken,renameTerm,map_cases,map_empty]
@[simp] theorem wcf {n : Nat} (f w : Term n) (c : Code 2) :
    weaken (cf c f w)=cf c (weaken f) (weaken w) := by
  simp [cf,weaken,renameTerm,map_cases,map_empty]

/-- Exact open checker implication to be supplied by the physical compiler proof.
    e,u,F,w,z are original variables 4,3,2,1,0 respectively. -/
def Transport (q : Code 5) (k : Code 1) (c : Code 2)
    (E : Code 1) (U : Code 2) (R : Code 5) : Form 5 :=
  .imp (qf q (v4) (v3) (kf k (v2)) (cf c (v2) (v1)) (v0))
    (qf q (ef E (v4)) (uf U (v4) (v3)) (v2) (v1)
      (rf R (v4) (v3) (v2) (v1) (v0)))

theorem canInstance {n : Nat} {Γ : List (Form n)}
    (can : CanonGuard) (k : Code 1) (h : Derives [] (canf can (kf k (v0)) : Form 1))
    (f : Term n) : Derives Γ (canf can (kf k f)) := by
  have hh := Derives.sub (fun _ : Fin 1 => f) h
  apply Derives.weak (Γ:=[]) (by simp)
  simpa only [sca,sk,substTerm,v0] using hh

/-- Once the exact open object transport and canonicality proofs have been
    discharged, the universally quantified response for the transformed internal
    candidate follows by actual first-order inference, not a truth axiom. -/
theorem every_transport (q : Code 5) (can : CanonGuard) (k E : Code 1) (c U : Code 2) (R : Code 5)
    (hc : Derives [] (canf can (kf k (v0)) : Form 1))
    (ht : Derives [] (Transport q k c E U R)) :
    Derives [everyCan q can (v1) (v0)]
      (every q (ef E (v1)) (uf U (v1) (v0)) : Form 2) := by
  apply Derives.allI
  apply Derives.allI
  let Γ : List (Form 4) := [everyCan q can (v3) (v2)]
  simp only [List.map_cons,List.map_nil,up,subst,severy,severyCan,sD,sDcan,sresponse,sca,se,su,sq,subst_lift,subst_shift,substTerm,wv0,wv1,wv2,wv3,wef,wuf,wkf,wcf]
  change Derives Γ (response q (ef E (v3)) (uf U (v3) (v2)) (v1) (v0))
  have hcan : Derives Γ (everyCan q can (v3) (v2)) := .hyp (by simp [Γ])
  have hF := Derives.allE (kf k (v1)) hcan
  have hw := Derives.allE (cf c (v1) (v0)) hF
  simp only [everyCan,instanceOf,subst,sresponse,sca,sk,sc,subst_lift,subst_plug,substTerm,liftSub,plug,v0,v1,v2,v3,v4,Fin.cases_zero,Fin.cases_succ,wkf,wcf] at hw
  change Derives Γ (.imp (canf can (kf k (v1)))
    (response q (v3) (v2) (kf k (v1)) (cf c (v1) (v0)))) at hw
  have hz := Derives.impE hw (canInstance can k hc (v1))
  apply Derives.exE hz
  let Δ : List (Form 5) := [qf q (v4) (v3) (kf k (v2)) (cf c (v2) (v1)) (v0),
    everyCan q can (v4) (v3)]
  simp only [List.map_cons,List.map_nil,up,subst,severy,severyCan,sD,sDcan,sresponse,sca,se,su,sq,subst_lift,subst_shift,substTerm,wv0,wv1,wv2,wv3,wef,wuf,wkf,wcf]
  simp only [Γ,List.map_cons,List.map_nil,up,subst,severy,severyCan,subst_shift,wv2,wv3]
  change Derives Δ (response q (ef E (v4)) (uf U (v4) (v3)) (v2) (v1))
  have hq : Derives Δ (qf q (v4) (v3) (kf k (v2)) (cf c (v2) (v1)) (v0)) :=
    .hyp (by simp [Δ])
  have htr : Derives Δ (Transport q k c E U R) := .weak (by simp) ht
  have hout := Derives.impE htr hq
  apply Derives.exI (rf R (v4) (v3) (v2) (v1) (v0))
  simp only [instanceOf,sq,subst_plug,substTerm,plug,v0,Fin.cases_zero]
  exact hout

theorem Dcan_to_D (q : Code 5) (can : CanonGuard) (k E : Code 1) (c U : Code 2) (R : Code 5)
    (hc : Derives [] (canf can (kf k (v0)) : Form 1))
    (ht : Derives [] (Transport q k c E U R)) :
    Derives [] (.imp (Dcan q can) (D q) : Form 0) := by
  apply Derives.impI
  apply Derives.exE (Derives.hyp (by simp) : Derives [Dcan q can] (Dcan q can : Form 0))
  let Γ : List (Form 1) := [.some (everyCan q can (v1) (v0)), Dcan q can]
  simp only [List.map_cons,List.map_nil,up,subst,severy,severyCan,sD,sDcan,sresponse,sca,se,su,sq,subst_lift,subst_shift,substTerm,wv0,wv1,wv2,wv3,wef,wuf,wkf,wcf]
  change Derives Γ (D q : Form 1)
  have hu : Derives Γ (.some (everyCan q can (v1) (v0))) := .hyp (by simp [Γ])
  apply Derives.exE hu
  let Δ : List (Form 2) := [everyCan q can (v1) (v0),
    .some (everyCan q can (v2) (v0)), Dcan q can]
  simp only [List.map_cons,List.map_nil,up,subst,severy,severyCan,sD,sDcan,sresponse,sca,se,su,sq,subst_lift,subst_shift,substTerm,wv0,wv1,wv2,wv3,wef,wuf,wkf,wcf]
  simp only [Γ,List.map_cons,List.map_nil,up,subst,severy,severyCan,sD,sDcan,subst_shift,wv0,wv1,wv2]
  change Derives Δ (D q : Form 2)
  have hr := every_transport q can k E c U R hc ht
  have hr' : Derives Δ (every q (ef E (v1)) (uf U (v1) (v0))) :=
    .weak (by intro a ha; simp at ha; subst a; simp [Δ]) hr
  apply Derives.exI (ef E (v1))
  apply Derives.exI (uf U (v1) (v0))
  simp only [instanceOf,subst,severy,substTerm,liftSub,plug,v0,v1,Fin.cases_zero,Fin.cases_succ,subst_plug]
  exact hr'

theorem D_to_Dcan (q : Code 5) (can : CanonGuard) :
    Derives [] (.imp (D q) (Dcan q can) : Form 0) := by
  apply Derives.impI
  apply Derives.exE (Derives.hyp (by simp) : Derives [D q] (D q : Form 0))
  let Γ : List (Form 1) := [.some (every q (v1) (v0)), D q]
  simp only [List.map_cons,List.map_nil,up,subst,severy,severyCan,sD,sDcan,sresponse,sca,se,su,sq,subst_lift,subst_shift,substTerm,wv0,wv1,wv2,wv3,wef,wuf,wkf,wcf]
  change Derives Γ (Dcan q can : Form 1)
  have hu : Derives Γ (.some (every q (v1) (v0))) := .hyp (by simp [Γ])
  apply Derives.exE hu
  let Δ : List (Form 2) := [every q (v1) (v0),
    .some (every q (v2) (v0)), D q]
  simp only [List.map_cons,List.map_nil,up,subst,severy,severyCan,sD,sDcan,sresponse,sca,se,su,sq,subst_lift,subst_shift,substTerm,wv0,wv1,wv2,wv3,wef,wuf,wkf,wcf]
  simp only [Γ,List.map_cons,List.map_nil,up,subst,severy,severyCan,sD,sDcan,subst_shift,wv0,wv1,wv2]
  change Derives Δ (Dcan q can : Form 2)
  apply Derives.exI (v1)
  apply Derives.exI (v0)
  simp only [List.map_cons,List.map_nil,up,subst,severy,severyCan,sD,sDcan,sresponse,sca,se,su,sq,subst_lift,subst_shift,substTerm,wv0,wv1,wv2,wv3,wef,wuf,wkf,wcf]
  simp only [instanceOf,subst,severyCan,substTerm,liftSub,plug,v0,v1,Fin.cases_zero,Fin.cases_succ,subst_plug]
  change Derives Δ (everyCan q can (v1) (v0))
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  let Ω : List (Form 4) := [canf can (v1),every q (v3) (v2),
    .some (every q (v4) (v0)), D q]
  simp only [List.map_cons,List.map_nil,up,subst,severy,severyCan,sD,sDcan,sresponse,sca,se,su,sq,subst_lift,subst_shift,substTerm,wv0,wv1,wv2,wv3,wef,wuf,wkf,wcf]
  simp only [Δ,List.map_cons,List.map_nil,up,subst,severy,severyCan,sD,sDcan,subst_shift,wv0,wv1,wv2,wv3]
  change Derives Ω (response q (v3) (v2) (v1) (v0))
  have h : Derives Ω (every q (v3) (v2)) := .hyp (by simp [Ω])
  have h' := Derives.allE (v0) (Derives.allE (v1) h)
  simpa only [every,instanceOf,subst,sresponse,subst_lift,subst_plug,substTerm,liftSub,plug,v0,v1,v2,v3,v4,Fin.cases_zero,Fin.cases_succ] using h'

/-- Exact negative-proof direction required for transferring canonical nonproof
    to the original sentence. Both hypotheses remain actual object derivations. -/
theorem notD_to_notDcan (q : Code 5) (can : CanonGuard) (k E : Code 1) (c U : Code 2) (R : Code 5)
    (hc : Derives [] (canf can (kf k v0) : Form 1))
    (ht : Derives [] (Transport q k c E U R))
    (hd : Derives [] (.not (D q) : Form 0)) :
    Derives [] (.not (Dcan q can) : Form 0) := by
  apply Derives.notI
  have hi : Derives [Dcan q can] (.imp (Dcan q can) (D q)) :=
    .weak (by simp) (Dcan_to_D q can k E c U R hc ht)
  exact .notE (.weak (by simp) hd) (.impE hi (.hyp (by simp)))

theorem notDcan_to_notD (q : Code 5) (can : CanonGuard)
    (hd : Derives [] (.not (Dcan q can) : Form 0)) :
    Derives [] (.not (D q) : Form 0) := by
  apply Derives.notI
  have hi : Derives [D q] (.imp (D q) (Dcan q can)) :=
    .weak (by simp) (D_to_Dcan q can)
  exact .notE (.weak (by simp) hd) (.impE hi (.hyp (by simp)))

theorem D_to_can_proof (q : Code 5) (can : CanonGuard)
    (h : Derives [] (D q : Form 0)) :
    Derives [] (Dcan q can : Form 0) := .impE (D_to_Dcan q can) h

theorem can_to_D_proof (q : Code 5) (can : CanonGuard) (k E : Code 1) (c U : Code 2) (R : Code 5)
    (hc : Derives [] (canf can (kf k v0) : Form 1))
    (ht : Derives [] (Transport q k c E U R))
    (h : Derives [] (Dcan q can : Form 0)) :
    Derives [] (D q : Form 0) := .impE (Dcan_to_D q can k E c U R hc ht) h

/-- Fixed-point canonical restriction needs only the actual normalization
    idempotence object theorem, not a separate formed Can predicate. -/
def Dfixed {n : Nat} (q : Code 5) (k : Code 1) : Form n := Dcan q (.fixed k)

theorem Dfixed_to_D (q : Code 5) (k E : Code 1) (c U : Code 2) (R : Code 5)
    (idem : Derives [] (.eq (kf k (kf k v0)) (kf k v0) : Form 1))
    (ht : Derives [] (Transport q k c E U R)) :
    Derives [] (.imp (Dfixed q k) (D q) : Form 0) :=
  Dcan_to_D q (.fixed k) k E c U R idem ht

theorem D_to_Dfixed (q : Code 5) (k : Code 1) :
    Derives [] (.imp (D q) (Dfixed q k) : Form 0) :=
  D_to_Dcan q (.fixed k)

theorem negative_fixed_transfer (q : Code 5) (k E : Code 1) (c U : Code 2) (R : Code 5)
    (idem : Derives [] (.eq (kf k (kf k v0)) (kf k v0) : Form 1))
    (ht : Derives [] (Transport q k c E U R))
    (hd : Derives [] (.not (D q) : Form 0)) :
    Derives [] (.not (Dfixed q k) : Form 0) :=
  notD_to_notDcan q (.fixed k) k E c U R idem ht hd

/-- Move the canonical guard inside the unbounded existential, the actual
    quantifier prefix needed for finite Herbrand/KPT extraction. -/
def guardedResponse {n : Nat} (q : Code 5) (can : CanonGuard) (e u f w : Term n) : Form n :=
  .some (.imp (canf can (weaken f))
    (qf q (weaken e) (weaken u) (weaken f) (weaken w) v0))

@[simp] theorem sguarded {n m : Nat} (s : Sub n m) (q : Code 5) (can : CanonGuard)
    (e u f w : Term n) :
    subst s (guardedResponse q can e u f w)=
      guardedResponse q can (substTerm s e) (substTerm s u) (substTerm s f) (substTerm s w) := by
  simp only [guardedResponse,subst,sca,sq,subst_lift]
  rfl

theorem excludedMiddle {n : Nat} {Γ : List (Form n)} (p : Form n) :
    Derives Γ (.or p (.not p)) := by
  apply Derives.dne
  apply Derives.notI
  let Δ := (.not (.or p (.not p)))::Γ
  change Derives Δ .falsum
  have hn : Derives Δ (.not (.or p (.not p))) := .hyp (by simp [Δ])
  have hnp : Derives Δ (.not p) := by
    apply Derives.notI
    exact .notE (.weak (by intro a ha; exact List.mem_cons_of_mem _ ha) hn)
      (.orL (.hyp (by simp)))
  exact .notE hn (.orR hnp)

theorem guard_to_prenex {n : Nat} {Γ : List (Form n)} (q : Code 5) (can : CanonGuard)
    (e u f w : Term n)
    (h : Derives Γ (.imp (canf can f) (response q e u f w))) :
    Derives Γ (guardedResponse q can e u f w) := by
  apply Derives.orE (excludedMiddle (Γ:=Γ) (canf can f))
  · let Δ := canf can f :: Γ
    have hp : Derives Δ (canf can f) := .hyp (by simp [Δ])
    have hr := Derives.impE (.weak (by intro a ha; simp [Δ,ha]) h) hp
    apply Derives.exE hr
    -- z is the actual existential reply; guard it without changing witness.
    simp only [up,sguarded,subst_shift]
    apply Derives.exI v0
    simp only [instanceOf,subst,sca,sq,subst_plug,substTerm,plug,v0,Fin.cases_zero]
    apply Derives.impI
    exact .hyp (by simp [response])
  · let Δ := .not (canf can f) :: Γ
    change Derives Δ (guardedResponse q can e u f w)
    apply Derives.exI (ATG.BinaryPVBaseAxioms.z)
    simp only [instanceOf,subst,sca,sq,subst_plug,substTerm,plug,v0,Fin.cases_zero]
    apply Derives.impI
    exact .falseE (Derives.notE (p:=canf can f) (.hyp (by simp [Δ])) (.hyp (by simp)))

theorem prenex_to_guard {n : Nat} {Γ : List (Form n)} (q : Code 5) (can : CanonGuard)
    (e u f w : Term n)
    (h : Derives Γ (guardedResponse q can e u f w)) :
    Derives Γ (.imp (canf can f) (response q e u f w)) := by
  apply Derives.impI
  let Δ := canf can f :: Γ
  have hg : Derives Δ (guardedResponse q can e u f w) :=
    .weak (by intro a ha; simp [Δ,ha]) h
  apply Derives.exE hg
  simp only [up,sresponse,subst_shift]
  apply Derives.exI v0
  simp only [instanceOf,sq,subst_plug,substTerm,plug,v0,Fin.cases_zero]
  have hp : Derives
      ((.imp (canf can (weaken f)) (qf q (weaken e) (weaken u) (weaken f) (weaken w) v0)) ::
        Δ.map up) (canf can (weaken f)) := by
    apply Derives.hyp
    simp [Δ,up,sca,subst_shift]
  exact .impE (.hyp (by simp [guardedResponse])) hp

def everyPrenex {n : Nat} (q : Code 5) (can : CanonGuard) (e u : Term n) : Form n :=
  .all (.all (guardedResponse q can (weaken (weaken e)) (weaken (weaken u)) v1 v0))
def Dprenex {n : Nat} (q : Code 5) (can : CanonGuard) : Form n :=
  .some (.some (everyPrenex q can v1 v0))

@[simp] theorem severyPrenex {n m : Nat} (s : Sub n m) (q : Code 5) (can : CanonGuard) (e u : Term n) :
    subst s (everyPrenex q can e u)=everyPrenex q can (substTerm s e) (substTerm s u) := by
  simp only [everyPrenex,subst,sguarded,subst_lift]
  rfl
@[simp] theorem sDprenex {n m : Nat} (s : Sub n m) (q : Code 5) (can : CanonGuard) :
    subst s (Dprenex q can : Form n)=(Dprenex q can : Form m) := by
  simp only [Dprenex,subst,severyPrenex]
  rfl

theorem allCan_to_prenex (q : Code 5) (can : CanonGuard) :
    Derives [(everyCan q can v1 v0 : Form 2)] (everyPrenex q can v1 v0) := by
  apply Derives.allI
  apply Derives.allI
  simp only [List.map_cons,List.map_nil,up,severyCan,subst_shift,wv0,wv1,wv2]
  let Γ : List (Form 4) := [everyCan q can v3 v2]
  change Derives Γ (guardedResponse q can v3 v2 v1 v0)
  have h : Derives Γ (everyCan q can v3 v2) := .hyp (by simp [Γ])
  have h' := Derives.allE v0 (Derives.allE v1 h)
  apply guard_to_prenex
  simpa only [everyCan,instanceOf,subst,sresponse,sca,subst_lift,subst_plug,substTerm,liftSub,plug,v0,v1,v2,v3,v4,Fin.cases_zero,Fin.cases_succ] using h'

theorem allPrenex_to_can (q : Code 5) (can : CanonGuard) :
    Derives [(everyPrenex q can v1 v0 : Form 2)] (everyCan q can v1 v0) := by
  apply Derives.allI
  apply Derives.allI
  simp only [List.map_cons,List.map_nil,up,severyPrenex,subst_shift,wv0,wv1,wv2]
  let Γ : List (Form 4) := [everyPrenex q can v3 v2]
  change Derives Γ (.imp (canf can v1) (response q v3 v2 v1 v0))
  have h : Derives Γ (everyPrenex q can v3 v2) := .hyp (by simp [Γ])
  have h' := Derives.allE v0 (Derives.allE v1 h)
  apply prenex_to_guard
  simpa only [everyPrenex,instanceOf,subst,sguarded,subst_lift,subst_plug,substTerm,liftSub,plug,v0,v1,v2,v3,v4,Fin.cases_zero,Fin.cases_succ] using h'

theorem Dcan_to_prenex (q : Code 5) (can : CanonGuard) :
    Derives [] (.imp (Dcan q can) (Dprenex q can) : Form 0) := by
  apply Derives.impI
  apply Derives.exE (Derives.hyp (by simp) : Derives [Dcan q can] (Dcan q can : Form 0))
  let Γ : List (Form 1) := [.some (everyCan q can v1 v0), Dcan q can]
  simp only [List.map_cons,List.map_nil,up,sDcan,sDprenex]
  change Derives Γ (Dprenex q can : Form 1)
  have hu : Derives Γ (.some (everyCan q can v1 v0)) := .hyp (by simp [Γ])
  apply Derives.exE hu
  let Δ : List (Form 2) := [everyCan q can v1 v0,.some (everyCan q can v2 v0),Dcan q can]
  simp only [Γ,List.map_cons,List.map_nil,up,subst,severyCan,sDcan,sDprenex,subst_shift,wv0,wv1,wv2,subst_lift]
  change Derives Δ (Dprenex q can : Form 2)
  have hr : Derives Δ (everyPrenex q can v1 v0) :=
    .weak (by intro a ha; simp at ha; subst a; simp [Δ]) (allCan_to_prenex q can)
  apply Derives.exI v1
  apply Derives.exI v0
  simp only [instanceOf,subst,severyPrenex,substTerm,liftSub,plug,v0,v1,Fin.cases_zero,Fin.cases_succ,subst_plug]
  exact hr

theorem Dprenex_to_can (q : Code 5) (can : CanonGuard) :
    Derives [] (.imp (Dprenex q can) (Dcan q can) : Form 0) := by
  apply Derives.impI
  apply Derives.exE (Derives.hyp (by simp) : Derives [Dprenex q can] (Dprenex q can : Form 0))
  let Γ : List (Form 1) := [.some (everyPrenex q can v1 v0), Dprenex q can]
  simp only [List.map_cons,List.map_nil,up,sDcan,sDprenex]
  change Derives Γ (Dcan q can : Form 1)
  have hu : Derives Γ (.some (everyPrenex q can v1 v0)) := .hyp (by simp [Γ])
  apply Derives.exE hu
  let Δ : List (Form 2) := [everyPrenex q can v1 v0,.some (everyPrenex q can v2 v0),Dprenex q can]
  simp only [Γ,List.map_cons,List.map_nil,up,subst,severyPrenex,sDcan,sDprenex,subst_shift,wv0,wv1,wv2,subst_lift]
  change Derives Δ (Dcan q can : Form 2)
  have hr : Derives Δ (everyCan q can v1 v0) :=
    .weak (by intro a ha; simp at ha; subst a; simp [Δ]) (allPrenex_to_can q can)
  apply Derives.exI v1
  apply Derives.exI v0
  simp only [instanceOf,subst,severyCan,substTerm,liftSub,plug,v0,v1,Fin.cases_zero,Fin.cases_succ,subst_plug]
  exact hr

#print axioms allCan_to_prenex
#print axioms allPrenex_to_can
#print axioms Dcan_to_prenex
#print axioms Dprenex_to_can

#print axioms excludedMiddle
#print axioms guard_to_prenex
#print axioms prenex_to_guard

#print axioms Dfixed_to_D
#print axioms D_to_Dfixed
#print axioms negative_fixed_transfer

#print axioms notD_to_notDcan
#print axioms notDcan_to_notD
#print axioms D_to_can_proof
#print axioms can_to_D_proof

#print axioms canInstance
#print axioms every_transport
#print axioms Dcan_to_D
#print axioms D_to_Dcan
end ROOT2159
