import Std
namespace R2913

abbrev Prefix := List Bool

inductive Fail (W : Type) where
  | root (w : W)
  | fork (p : Prefix)
  | leaf (p : Prefix)

def first {W : Type} (dummy : W) : Fail W → Prefix × W
  | .root w => ([],w)
  | .fork p => (p,dummy)
  | .leaf p => (p,dummy)

def second {W : Type} (dummy : W) (route : Prefix→W→Bool)
    (f : Fail W) (a : W) : Prefix × W :=
  match f with
  | .fork p => (p ++ [route p a],a)
  | _ => first dummy f

-- A verdict's actual bounded certificate either carries an actual
-- witness, or is NO and rejects the submitted challenge.
def Reply {W : Type} (T : Prefix → Option Bool) (V : Prefix → W → Prop)
    (c : Prefix × W) (a : W) : Prop :=
  ∃ b, T c.1 = some b ∧ (if b then V c.1 a else ¬ V c.1 c.2)

def FailSound {W : Type} (n : Nat) (T : Prefix→Option Bool)
    (ok : Prefix→Bool) (V : Prefix→W→Prop) : Fail W → Prop
  | .root w => T [] ≠ some true ∧ V [] w
  | .fork p => p.length < n ∧ T p = some true ∧
      T (p ++ [false]) ≠ some true ∧ T (p ++ [true]) ≠ some true
  | .leaf p => p.length = n ∧ T p = some true ∧ ok p = false

def walk {W : Type} (T : Prefix→Option Bool) (ok : Prefix→Bool)
    (p : Prefix) : Nat → Except (Fail W) Prefix
  | 0 => if ok p then .ok p else .error (.leaf p)
  | k+1 =>
      if T (p++[false])=some true then walk T ok (p++[false]) k
      else if T (p++[true])=some true then walk T ok (p++[true]) k
      else .error (.fork p)

def search {W : Type} (n : Nat) (T : Prefix→Option Bool)
    (ok : Prefix→Bool) (w : W) : Except (Fail W) Prefix :=
  if T []=some true then walk T ok [] n else .error (.root w)

theorem walk_spec {W : Type} (n : Nat) (T : Prefix→Option Bool)
    (ok : Prefix→Bool) (V : Prefix→W→Prop) (p : Prefix) (k : Nat)
    (hp : p.length+k=n) (ht : T p=some true) :
    match (walk T ok p k : Except (Fail W) Prefix) with
    | .ok x => ok x=true ∧ x.length=n
    | .error f => FailSound n T ok V f := by
  induction k generalizing p with
  | zero =>
    cases hok : ok p
    · simpa [walk,hok,FailSound] using And.intro (by omega : p.length=n) (And.intro ht hok)
    · simp [walk,hok]
      omega
  | succ k ih =>
    by_cases h0 : T (p++[false])=some true
    · simpa only [walk,if_pos h0] using ih (p++[false]) (by simp; omega) h0
    · by_cases h1 : T (p++[true])=some true
      · simpa only [walk,if_neg h0,if_pos h1] using ih (p++[true]) (by simp; omega) h1
      · simp [walk,h0,h1,FailSound,ht]
        omega

theorem search_spec {W : Type} (n : Nat) (T : Prefix→Option Bool)
    (ok : Prefix→Bool) (V : Prefix→W→Prop) (w : W)
    (hw : V [] w) :
    match search n T ok w with
    | .ok p => ok p=true ∧ p.length=n
    | .error f => FailSound n T ok V f := by
  by_cases h : T []=some true
  · simpa only [search,if_pos h] using walk_spec n T ok V [] n (by simp) h
  · simp [search,h,FailSound,hw]

theorem defeat_two {W : Type} (n : Nat) (T : Prefix→Option Bool)
    (ok : Prefix→Bool) (V : Prefix→W→Prop) (dummy : W)
    (route : Prefix→W→Bool)
    (route_ok : ∀ p w, p.length<n → V p w → V (p++[route p w]) w)
    (leaf_ok : ∀ p w, p.length=n → V p w → ok p=true)
    (f : Fail W) (hf : FailSound n T ok V f) :
    ¬ ∃ a b, Reply T V (first dummy f) a ∧ Reply T V (second dummy route f a) b := by
  rintro ⟨a,b,ha,hb⟩
  cases f with
  | root w =>
    simp [FailSound] at hf
    obtain ⟨v,hv,hs⟩ := ha
    change T []=some v at hv
    change (if v then V [] a else ¬ V [] w) at hs
    cases v
    · exact hs hf.2
    · exact hf.1 hv
  | leaf p =>
    simp [FailSound] at hf
    obtain ⟨v,hv,hs⟩ := ha
    change T p=some v at hv
    change (if v then V p a else ¬ V p dummy) at hs
    rw [hf.2.1] at hv
    have htrue : v=true := by simpa using hv.symm
    subst v
    have hx := leaf_ok p a hf.1 hs
    simp_all
  | fork p =>
    simp [FailSound] at hf
    obtain ⟨v,hv,hs⟩ := ha
    change T p=some v at hv
    change (if v then V p a else ¬ V p dummy) at hs
    rw [hf.2.1] at hv
    have htrue : v=true := by simpa using hv.symm
    subst v
    have hchild := route_ok p a hf.1 hs
    obtain ⟨v',hv',hs'⟩ := hb
    change T (p++[route p a])=some v' at hv'
    change (if v' then V (p++[route p a]) b else ¬ V (p++[route p a]) a) at hs'
    cases v'
    · exact hs' hchild
    · cases hr : route p a
      · rw [hr] at hv'
        exact hf.2.2.1 hv'
      · rw [hr] at hv'
        exact hf.2.2.2 hv'

-- In a variable roster, build one actual descriptor per failing
-- search. A hypothetical two-reply witness theorem for every list
-- of descriptors contradicts simultaneous failure, without collecting
-- independently existing counterexamples.
theorem roster_defeat {W : Type} (q n : Nat) (T : Fin q→Prefix→Option Bool)
    (ok : Prefix→Bool) (V : Prefix→W→Prop) (dummy w : W)
    (route : Prefix→W→Bool)
    (route_ok : ∀ p w, p.length<n → V p w → V (p++[route p w]) w)
    (leaf_ok : ∀ p w, p.length=n → V p w → ok p=true)
    (hw : V [] w)
    (witnessing : ∀ fs : Fin q→Fail W, ∃ i a b,
      Reply (T i) V (first dummy (fs i)) a ∧
      Reply (T i) V (second dummy route (fs i) a) b) :
    ∃ i p, search n (T i) ok w = .ok p ∧ ok p=true := by
  classical
  let fs : Fin q→Fail W := fun i =>
    match search n (T i) ok w with
    | .error f => f
    | .ok _ => .root w
  obtain ⟨i,a,b,ha,hb⟩ := witnessing fs
  have spec := search_spec n (T i) ok V w hw
  cases h : search n (T i) ok w with
  | ok p =>
    rw [h] at spec
    exact ⟨i,p,h,spec.1⟩
  | error f =>
    rw [h] at spec
    have hfs : fs i=f := by simp [fs,h]
    rw [hfs] at ha hb
    exact False.elim (defeat_two n (T i) ok V dummy route route_ok leaf_ok f spec ⟨a,b,ha,hb⟩)

#print axioms walk_spec
#print axioms search_spec
#print axioms defeat_two
#print axioms roster_defeat
end R2913
