import Std
namespace A2341

def betAll (capital : Nat) (b : Bool) : Nat :=
  if b then 2*capital else 0

theorem fair_bet (capital : Nat) :
    betAll capital false + betAll capital true = 2*capital := by simp [betAll]

def runBets : Nat → Nat → Nat
  | 0,c => c
  | n+1,c => runBets n (2*c)

theorem success_gain (n c : Nat) : runBets n c = 2^n*c := by
  induction n generalizing c with
  | zero => simp [runBets]
  | succ n ih => simp [runBets,ih,Nat.pow_succ,Nat.mul_assoc]

theorem exponent_margin (m i : Nat) (h : i≤m) (hm : 2≤m) :
    4*m ≥ 2*m+2+i+(m-2) := by omega

theorem packed_joint_budget (a b c cap : Nat) (h : a+b+c≤cap) :
    a+b≤cap := by omega

theorem omitted_under_lift {F W D : Type} (Val : F → W → Prop)
    (anchor : F) (decode : D → W) (safe : ∀ d, ¬ Val anchor (decode d))
    (d : D) : ¬ Val anchor (decode d) := safe d

theorem negative_reply_local {F W : Type} (Val : F → W → Prop)
    (anchor : F) (represented : W → Prop)
    (ho : ∀ w, represented w → ¬ Val anchor w) (w : W)
    (hw : represented w) : ¬ Val anchor w := ho w hw

#print axioms fair_bet
#print axioms success_gain
#print axioms exponent_margin
#print axioms packed_joint_budget
#print axioms omitted_under_lift
#print axioms negative_reply_local
end A2341
