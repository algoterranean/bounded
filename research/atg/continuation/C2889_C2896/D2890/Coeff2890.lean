import Std
namespace D2890

def ev (t : Int) : List Int → Int
  | [] => 0
  | a::as => a+t*ev t as

def plus : List Int → List Int → List Int
  | [],bs => bs
  | as,[] => as
  | a::as,b::bs => (a+b)::plus as bs

def scale (k : Int) (as : List Int) := as.map (fun a=>k*a)

def times : List Int → List Int → List Int
  | [],_ => []
  | a::as,bs => plus (scale a bs) (0::times as bs)

theorem ev_plus (t : Int) (as bs : List Int) :
    ev t (plus as bs) = ev t as + ev t bs := by
  induction as generalizing bs with
  | nil => simp [plus,ev]
  | cons a as ih =>
    cases bs with
    | nil => simp [plus,ev]
    | cons b bs =>
      simp only [plus,ev,ih,Int.mul_add]
      ac_rfl

theorem ev_scale (t k : Int) (as : List Int) :
    ev t (scale k as) = k*ev t as := by
  induction as with
  | nil => simp [scale,ev]
  | cons a as ih =>
    simp only [scale,List.map_cons,ev]
    have hh : ev t (List.map (fun a=>k*a) as)=k*ev t as := ih
    rw [hh,Int.mul_add]
    congr 1
    ac_rfl

theorem ev_times (t : Int) (as bs : List Int) :
    ev t (times as bs) = ev t as * ev t bs := by
  induction as with
  | nil => simp [times,ev]
  | cons a as ih =>
    simp only [times,ev_plus,ev_scale,ev,Int.zero_add,ih,Int.add_mul]
    ac_rfl

/-- Degree bounds are represented by literal coefficient lengths. -/
theorem plus_length (as bs : List Int) :
    (plus as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [plus]
  | cons a as ih =>
    cases bs with
    | nil => simp [plus]
    | cons b bs => simp [plus,ih]

theorem times_length_upper (as bs : List Int) :
    (times as bs).length ≤ as.length+bs.length := by
  induction as with
  | nil => simp [times]
  | cons a as ih =>
    rw [times,plus_length]
    simp [scale]
    omega

#print axioms ev_plus
#print axioms ev_scale
#print axioms ev_times
#print axioms plus_length
#print axioms times_length_upper
end D2890
