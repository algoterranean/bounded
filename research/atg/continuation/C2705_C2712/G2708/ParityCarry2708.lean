import Std
namespace ATG.G2708

def parity : List Bool→Bool
  | [] => false
  | b::bs => b != parity bs

/-- Little-endian list, output running parity from the HIGH end. -/
def scan : List Bool→List Bool
  | [] => []
  | b::bs => parity (b::bs)::scan bs

def inputWord : List Bool→Nat
  | [] => 0
  | b::bs => b.toNat+2*inputWord bs

def expanded : List Bool→Nat
  | [] => 0
  | b::bs => (if b then 3 else 0)+4*expanded bs

def rawPack : List Bool→Nat
  | []=>0
  | b::bs=>(if b then 6 else 0)+4*rawPack bs

def carryAt : List Bool→Nat→Nat→Nat
  | _,c,0=>c
  | [],c,_+1=>c
  | b::bs,c,k+1=>carryAt bs (((if b then 6 else 0)+c)/4) k

def ones : List Bool→Nat
  | []=>0
  | b::bs=>b.toNat+ones bs

/-- Count changes in low-to-high order including high boundary state s.
This count differs from internal adjacent changes by at most one. -/
def changesFrom : List Bool→Bool→Nat
  | [],_=>0
  | b::bs,s=>(b != (bs.headD s)).toNat+changesFrom bs s

theorem scan_head (xs:List Bool) : (scan xs).headD false=parity xs := by
  cases xs <;> rfl

theorem flips_exact (xs:List Bool) :
    changesFrom (scan xs) false=ones xs := by
  induction xs with
  | nil=>rfl
  | cons b bs ih=>
    simp only [scan,changesFrom,scan_head,parity,ones,ih]
    cases b <;> cases parity bs <;> rfl

theorem expanded_low (xs:List Bool) : expanded (scan xs)%2=(parity xs).toNat := by
  cases xs with
  | nil=>rfl
  | cons b bs =>
    change ((if parity (b::bs) then 3 else 0)+4*expanded (scan bs))%2=(parity (b::bs)).toNat
    cases parity (b::bs) <;> simp <;> omega

theorem raw_mul (xs:List Bool) : rawPack xs=2*expanded xs := by
  induction xs with
  | nil=>rfl
  | cons b bs ih =>
    cases b <;> simp [rawPack,expanded,ih,Nat.mul_add] <;> omega

/-- Carry-out of a raw 0/6 digit in radix 4 equals the digit bit
independently of previous carry in {0,1}. -/
theorem radix_step (b:Bool) (c:Nat) (hc:c≤1) :
    ((if b then 6 else 0)+c)/4=b.toNat := by
  cases b <;> simp <;> omega

theorem carries_exact (xs:List Bool) (c k:Nat) (hc:c≤1) (hk:k<xs.length) :
    carryAt xs c (k+1)=xs[k].toNat := by
  induction xs generalizing c k with
  | nil=>simp at hk
  | cons b bs ih =>
    cases k with
    | zero =>
      simp [carryAt,radix_step b c hc]
    | succ k =>
      have hk':k<bs.length:=by simpa using hk
      simp only [carryAt,radix_step b c hc]
      exact ih b.toNat k (by cases b <;> decide) hk'

/-- Paid actual natural quotient equals the radix carry plus the remaining
raw suffix; no assumed carry oracle. -/
theorem actual_quotient (xs:List Bool) (c k:Nat) (hk:k≤xs.length) :
    (c+rawPack xs)/4^k=carryAt xs c k+rawPack (xs.drop k) := by
  induction xs generalizing k c with
  | nil=>
    simp at hk
    subst k
    simp [rawPack,carryAt]
  | cons b bs ih =>
    cases k with
    | zero=>simp [carryAt]
    | succ k =>
      have hk':k≤bs.length:=by simpa using hk
      rw [Nat.pow_succ,Nat.mul_comm (4^k) 4,←Nat.div_div_eq_div_mul]
      simp only [rawPack,carryAt,List.drop_succ_cons]
      have hdiv:(c+((if b then 6 else 0)+4*rawPack bs))/4=
        ((if b then 6 else 0)+c)/4+rawPack bs:=by
        rw [show c+((if b then 6 else 0)+4*rawPack bs)=
          ((if b then 6 else 0)+c)+4*rawPack bs by omega,
          Nat.add_mul_div_left _ _ (by decide : 0<4),Nat.add_comm]
      rw [hdiv]
      exact ih _ _ hk'

/-- Bit change of the carry profile is exactly original input's one count;
terminal boundary adds at most one. -/
theorem carry_profile (xs:List Bool) :
    (List.ofFn (fun j:Fin (scan xs).length=>
      carryAt (scan xs) 0 (j.val+1) != 0))=scan xs := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_ofFn,carryAt]
    have he:=carries_exact (scan xs) 0 n (by decide) h2
    change (carryAt (scan xs) 0 (n+1) != 0)=(scan xs)[n]
    rw [he]
    cases (scan xs)[n] <;> rfl

#print axioms scan_head
#print axioms flips_exact
#print axioms expanded_low
#print axioms raw_mul
#print axioms radix_step
#print axioms carries_exact
#print axioms actual_quotient
#print axioms carry_profile
end ATG.G2708
