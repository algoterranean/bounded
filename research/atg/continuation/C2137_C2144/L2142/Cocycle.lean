import Std
namespace L2142

def finish {α : Type} (start : α) : List α → α
  | [] => start
  | x::xs => finish x xs

def xorScan {α : Type} (w : α → α → Bool) (start : α) : List α → Bool
  | [] => false
  | x::xs => xor (w start x) (xorScan w x xs)

theorem xor_telescopes {α : Type} (p : α → Bool) (start : α) (xs : List α) :
    xorScan (fun a b => xor (p a) (p b)) start xs =
      xor (p start) (p (finish start xs)) := by
  induction xs generalizing start with
  | nil => cases h : p start <;> simp [xorScan,finish,h]
  | cons x xs ih =>
    simp only [xorScan,finish,ih]
    cases h1 : p start <;> cases h2 : p x <;> cases h3 : p (finish x xs) <;> decide

theorem residual_zero_iff (w u v : Bool) :
    xor w (xor u v) = false ↔ w = xor u v := by
  cases w <;> cases u <;> cases v <;> decide

def intScan {α : Type} (w : α → α → Int) (start : α) : List α → Int
  | [] => 0
  | x::xs => w start x + intScan w x xs

theorem integer_telescopes {α : Type} (p : α → Int) (start : α) (xs : List α) :
    intScan (fun a b => p b - p a) start xs = p (finish start xs) - p start := by
  induction xs generalizing start with
  | nil => simp [intScan,finish]
  | cons x xs ih =>
    simp only [intScan,finish,ih]
    omega

-- Group law not assumed commutative. Contract each transition using a
-- matrix-like left action on per-state potentials, then telescope.
def prodScan {α G : Type} (mul : G → G → G) (I : G)
    (w : α → α → G) (start : α) : List α → G
  | [] => I
  | x::xs => mul (prodScan mul I w x xs) (w start x)

theorem product_contract {α G : Type} (mul : G → G → G) (I : G)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (leftId : ∀ a, mul I a = a)
    (w : α → α → G) (p : α → G)
    (localEq : ∀ a b, mul (w a b) (p a) = p b)
    (start : α) (xs : List α) :
    mul (prodScan mul I w start xs) (p start) = p (finish start xs) := by
  induction xs generalizing start with
  | nil => simp [prodScan,finish,leftId]
  | cons x xs ih =>
    simp only [prodScan,finish,assoc,localEq,ih]

-- Same result for edge/scan labels carried by a genuine transition
-- certificate, rather than a function depending only on state endpoints.
def PathOK {α G : Type} (mul : G → G → G) (p : α → G) (start : α) :
    List (α × G) → Prop
  | [] => True
  | (x,w)::xs => mul w (p start) = p x ∧ PathOK mul p x xs

def edgeProd {α G : Type} (mul : G → G → G) (I : G) :
    List (α × G) → G
  | [] => I
  | (_,w)::xs => mul (edgeProd mul I xs) w

def edgeFinish {α G : Type} (start : α) : List (α × G) → α
  | [] => start
  | (x,_)::xs => edgeFinish x xs

theorem certified_edge_contract {α G : Type} (mul : G → G → G) (I : G)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (leftId : ∀ a, mul I a = a) (p : α → G) (start : α)
    (xs : List (α × G)) (ok : PathOK mul p start xs) :
    mul (edgeProd mul I xs) (p start) = p (edgeFinish start xs) := by
  induction xs generalizing start with
  | nil => simp [edgeProd,edgeFinish,leftId]
  | cons x xs ih =>
    cases x with
    | mk next w =>
      have he : mul w (p start) = p next := ok.1
      have ht : PathOK mul p next xs := ok.2
      simp only [edgeProd,edgeFinish,assoc,he,ih next ht]

#print axioms xor_telescopes
#print axioms residual_zero_iff
#print axioms integer_telescopes
#print axioms product_contract
#print axioms certified_edge_contract
end L2142
