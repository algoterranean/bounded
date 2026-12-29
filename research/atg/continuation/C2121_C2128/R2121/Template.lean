namespace R2121
open ATG.BinaryPVFormation

-- Source-template certificate: actual original packet as opaque variable,
-- exact formed field destructors, public inputs, arbitrary actual formed codes.
inductive Template (p k : Nat) where
 | pub : Fin p → Template p k
 | packet : Fin k → Template p k
 | sign : Fin k → Template p k
 | assignment : Fin k → Template p k
 | call {n : Nat} : Code n → (Fin n→Template p k) → Template p k

abbrev FullN (p k : Nat) := ((p+k)+k)+k

def orig {p k : Nat} : Template p k → Term (p+k)
 | .pub i => .var (Fin.castAdd k i)
 | .packet i => .var (Fin.natAdd p i)
 | .sign i => unary signCode (.var (Fin.natAdd p i))
 | .assignment i => unary assignmentCode (.var (Fin.natAdd p i))
 | .call f ts => .app f (fun j=>orig (ts j))

def pubI {p k : Nat} (i : Fin p) : Fin (FullN p k) :=
  Fin.castAdd k (Fin.castAdd k (Fin.castAdd k i))
def signI {p k : Nat} (i : Fin k) : Fin (FullN p k) :=
  Fin.castAdd k (Fin.castAdd k (Fin.natAdd p i))
def assignmentI {p k : Nat} (i : Fin k) : Fin (FullN p k) :=
  Fin.castAdd k (Fin.natAdd (p+k) i)
def packetI {p k : Nat} (i : Fin k) : Fin (FullN p k) :=
  Fin.natAdd ((p+k)+k) i

def compact {p k : Nat} : Template p k → Term (FullN p k)
 | .pub i => .var (pubI i)
 | .packet i => .var (packetI i)
 | .sign i => .var (signI i)
 | .assignment i => .var (assignmentI i)
 | .call f ts => .app f (fun j=>compact (ts j))

def origEnv {p k : Nat} (u : Args p) (z : Args k) : Args (p+k) :=
  Fin.addCases u z
def fullEnv {p k : Nat} (u : Args p) (s a z : Args k) : Args (FullN p k) :=
  Fin.addCases (Fin.addCases (Fin.addCases u s) a) z

theorem templateExact {p k : Nat} : (t : Template p k) → ∀ u z,
    evalTerm (orig t) (origEnv u z)=
      evalTerm (compact t) (fullEnv u (fun i=>ev1 signCode (z i))
        (fun i=>ev1 assignmentCode (z i)) z)
 | .pub i, u,z => by simp [orig,compact,evalTerm,origEnv,fullEnv,pubI,Fin.addCases_left]
 | .packet i,u,z => by simp [orig,compact,evalTerm,origEnv,fullEnv,packetI,Fin.addCases_right]
 | .sign i,u,z => by
    change evalCode signCode (fun _=>origEnv u z (Fin.natAdd p i))=
      fullEnv u (fun i=>ev1 signCode (z i)) (fun i=>ev1 assignmentCode (z i)) z (signI i)
    simp [origEnv,fullEnv,signI,ev1,Fin.addCases_left,Fin.addCases_right]
 | .assignment i,u,z => by
    change evalCode assignmentCode (fun _=>origEnv u z (Fin.natAdd p i))=
      fullEnv u (fun i=>ev1 signCode (z i)) (fun i=>ev1 assignmentCode (z i)) z (assignmentI i)
    simp [origEnv,fullEnv,assignmentI,ev1,Fin.addCases_left,Fin.addCases_right]
 | .call f ts,u,z => by
    change evalCode f (fun j=>evalTerm (orig (ts j)) (origEnv u z))=
      evalCode f (fun j=>evalTerm (compact (ts j)) (fullEnv u (fun i=>ev1 signCode (z i))
        (fun i=>ev1 assignmentCode (z i)) z))
    congr 1
    funext j
    exact templateExact (ts j) u z

def forecast {p k : Nat} (fuel : Nat) (t : Template p k) (u : Args p) (s a : Args k) : Nat :=
  evalTerm (R2113.expandFuel fuel (compact t)) (fullEnv u s a (fun _=>0))

theorem forecastExact {p k : Nat} (fuel : Nat) (t : Template p k) (u : Args p) (z : Args k)
    (h : ∀ i : Fin k, R2113.termDep (R2113.expandFuel fuel (compact t)) (packetI i)=false) :
    evalTerm (orig t) (origEnv u z)=
      forecast fuel t u (fun i=>ev1 signCode (z i)) (fun i=>ev1 assignmentCode (z i)) := by
  rw [templateExact]
  unfold forecast
  rw [← R2113.evalExpand fuel (compact t) (fullEnv u (fun i=>ev1 signCode (z i)) (fun i=>ev1 assignmentCode (z i)) z)]
  apply R2113.termDep_sound
  intro j hj
  cases j using Fin.addCases with
  | left i => simp [fullEnv,Fin.addCases_left]
  | right i =>
    have hh := h i
    change R2113.termDep (R2113.expandFuel fuel (compact t)) (Fin.natAdd ((p+k)+k) i)=false at hh
    rw [hh] at hj
    contradiction

-- Concrete formed source: public sign + full marked witness, plus a
-- composed multiplier(private packet, caller zero). Dead private access
-- is eliminated by actual archived inlining.
def deadPacket : Template 0 1 :=
  .call (.compose (.app .mul (Fin.cases (.var 0) (fun _=>.var 1)) : Term 2))
    (Fin.cases (.packet 0) (fun _=>.call .zero Fin.elim0))
def demo : Template 0 1 :=
  .call .add (Fin.cases (.sign 0) (fun _=>
    .call .add (Fin.cases (.assignment 0) (fun _=>deadPacket))))
theorem demoBefore : R2113.termDep (compact demo) (packetI 0)=true := by decide
theorem demoAfter : R2113.termDep (R2113.expandFuel 4 (compact demo)) (packetI 0)=false := by decide
theorem demoForecast (z : Args 1) :
    evalTerm (orig demo) (origEnv (fun j=>Fin.elim0 j) z)=
      forecast 4 demo (fun j=>Fin.elim0 j) (fun i=>ev1 signCode (z i)) (fun i=>ev1 assignmentCode (z i)) :=
  forecastExact 4 demo _ z (fun i=>by
    have hi : i=0 := by apply Fin.ext; omega
    rw [hi]; exact demoAfter)

#print axioms templateExact
#print axioms forecastExact
#print axioms demoBefore
#print axioms demoAfter
#print axioms demoForecast
end R2121
