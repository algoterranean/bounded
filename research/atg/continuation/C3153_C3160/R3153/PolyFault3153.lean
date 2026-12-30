import MissedFamily3145
namespace PolyFault3153
open ATG.PaperII

def value : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*value bs

/-- Actual assignment tape little-endian carry: true flips to false,
    false flips to true and stops, empty tail is overflow. -/
def inc : List Bool → List Bool × Bool
  | [] => ([],true)
  | false::bs => (true::bs,false)
  | true::bs =>
    let (cs,o):=inc bs
    (false::cs,o)

theorem inc_len (xs:List Bool) : (inc xs).1.length=xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [inc,ih]

theorem inc_overflow (xs:List Bool) :
    (inc xs).2=true ↔ ∀ b∈xs,b=true := by
  induction xs with
  | nil => simp [inc]
  | cons b bs ih => cases b <;> simp [inc,ih]

theorem inc_value (xs:List Bool) :
    value (inc xs).1 + (if (inc xs).2 then 2^xs.length else 0)=value xs+1 := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    cases b with
    | false => simp [inc,value]; omega
    | true =>
      simp only [inc,value,if_true,Bool.false_eq_true,if_false,
        Nat.zero_add,List.length_cons,Nat.pow_succ]
      cases h:(inc bs).2 <;> simp [h] at ih ⊢ <;> omega

theorem inc_no_overflow (xs:List Bool)(h:(inc xs).2=false) :
    value (inc xs).1=value xs+1 := by
  have he:=inc_value xs
  simpa [h] using he

theorem inc_overflow_max (xs:List Bool)(h:(inc xs).2=true) :
    value xs+1=2^xs.length := by
  have hz:∀bs:List Bool,(∀ b∈bs,b=true)→ value (inc bs).1=0 := by
    intro bs hb
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have htrue:=hb b (by simp)
      subst b
      simp [inc,value,ih (fun c hc=>hb c (by simp [hc]))]
  have he:=inc_value xs
  rw [hz xs ((inc_overflow xs).1 h),h] at he
  simpa using he.symm

/-- Literal unique-fault family repair: if a machine computes SAT exactly
    except one known satisfiable actual raw, overriding it suffices. -/
def SAT (F:Word) : Prop := ∃w,markedVerifierGraph F w

def repair (g:Word→Bool)(bad:Word)(F:Word) : Bool :=
  if F=bad then true else g F

theorem known_missed_sat (b:Bool)(bs:List Bool) :
    SAT (MissedFamily3145.raw (b::bs)) := by
  exact ⟨[!b,true],[!b],rfl,MissedFamily3145.target (b::bs),rfl,
    MissedFamily3145.target_witness b bs⟩

theorem repair_correct (g:Word→Bool)(bad:Word)(B:Word→Prop)
    (hb:SAT bad)(hg:∀F,B F→F≠bad→(g F=true↔SAT F))
    (F:Word)(hF:B F) : repair g bad F=true↔SAT F := by
  by_cases h:F=bad
  · subst F; simp [repair,hb]
  · simp [repair,h,hg F hF h]

/-- Clock obstruction: a real run enumerating 2^M trials on six raw bits
    cannot have fixed degree d with M>3d. -/
theorem empty_clock_bound (M d t:Nat)(hlo:2^M≤t)(hhi:t≤8^d) : M≤3*d := by
  have h:2^M≤2^(3*d) := by
    calc
      2^M ≤ 8^d := le_trans hlo hhi
      _ = 2^(3*d) := by rw [show (8:Nat)=2^3 by decide,Nat.pow_mul]
  exact Nat.pow_le_pow_iff_right (by decide : 1<2) |>.mp h

#print axioms inc_len
#print axioms inc_overflow
#print axioms inc_value
#print axioms inc_no_overflow
#print axioms inc_overflow_max
#print axioms known_missed_sat
#print axioms repair_correct
#print axioms empty_clock_bound
end PolyFault3153
