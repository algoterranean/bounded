import Std
namespace ATG.G2684
/-- High-to-low running prefix parity, finite-state control exactly
as in D2674's parWord. Width leading-zero padding is inert at seed false. -/
def scan (s:Bool) : List Bool→List Bool
  | [] => []
  | b::bs => (s != b)::scan (s != b) bs
def unscan (s:Bool) : List Bool→List Bool
  | [] => []
  | b::bs => (s != b)::unscan b bs

theorem scan_inverse (s:Bool) (xs:List Bool) : unscan s (scan s xs)=xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    cases s <;> cases b <;> simp [scan,unscan,ih]

theorem inverse_scan (s:Bool) (xs:List Bool) : scan s (unscan s xs)=xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    cases s <;> cases b <;> simp [scan,unscan,ih]

def xzip : List Bool→List Bool→List Bool
  | [],_ => []
  | _,[] => []
  | a::as,b::bs => (a != b)::xzip as bs

theorem scan_linear (s t:Bool) (xs ys:List Bool) (h:xs.length=ys.length) :
    scan (s != t) (xzip xs ys)=xzip (scan s xs) (scan t ys) := by
  induction xs generalizing ys s t with
  | nil => cases ys <;> rfl
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      have h':as.length=bs.length:=by simpa using h
      have he:((s != t) != (a != b))=((s != a) != (t != b)):=by
        cases s <;> cases t <;> cases a <;> cases b <;> decide
      simp only [scan,xzip,he]
      rw [ih (s != a) (t != b) bs h'] -- order of generalized parameters checked below

theorem leading_zero_inert (xs:List Bool) :
    scan false (false::xs)=false::scan false xs := rfl

#print axioms scan_inverse
#print axioms inverse_scan
#print axioms scan_linear
#print axioms leading_zero_inert
end ATG.G2684
