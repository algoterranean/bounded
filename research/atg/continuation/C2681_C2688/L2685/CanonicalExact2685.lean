import PNP.Meta.PAFormulaSyntax
namespace ATG.PAResearch.L2685
open PNP.Meta.PA
set_option maxHeartbeats 3000000

-- A canonical code is a valid decoded syntax tree re-encoded with the
-- original numerical coding. No malformed number is silently normalized.
def canonTerm (n:Nat):Option Nat:=(decodeTerm n).map gnumTerm
def canonForm (n:Nat):Option Nat:=(decodeDF n).map gnumDF

def tagU (k x:Nat):Nat:=5*x+k
def tagB (k x y:Nat):Nat:=5*PNP.Meta.PA.pair x y+k



def lookup (r:List (Option Nat)) (i:Nat):Option Nat:=(r[i]?).getD none

def map2 (k:Nat) (a b:Option Nat):Option Nat:=a.bind (fun x=>b.map (tagB k x))

def branch2 (k:Nat) (r:List (Option Nat)) (n:Nat):Option Nat:=
  (unpair n).bind (fun ab=>map2 k (lookup r ab.1) (lookup r ab.2))

-- One step of course-of-values recursion on actual term codes.
def termStep (n:Nat) (r:List (Option Nat)):Option Nat:=
  if n%5=0 then some (tagU 0 (n/5))
  else if n%5=1 then if n/5=0 then some 1 else none
  else if n%5=2 then (lookup r (n/5)).map (tagU 2)
  else if n%5=3 then branch2 3 r (n/5)
  else if n%5=4 then branch2 4 r (n/5)
  else none


theorem lookup_range (f:Nat→Option Nat) {j n:Nat} (h:j<n):
    lookup ((List.range n).map f) j=f j:=by
  simp [lookup,List.getElem?_eq_getElem, h]

theorem branch2_range (f:Nat→Option Nat) (k d n:Nat)
    (h:d≤n) :branch2 k ((List.range n).map f) d =
      (unpair d).bind (fun ab=>map2 k (f ab.1) (f ab.2)):=by
  unfold branch2
  cases hu:unpair d with
  | none=>rfl
  | some ab=>
    obtain ⟨a,b⟩:=ab
    have hab:=unpair_lt hu
    simp only [Option.bind_some]
    rw [lookup_range f (Nat.lt_of_lt_of_le hab.1 h),lookup_range f (Nat.lt_of_lt_of_le hab.2 h)]

theorem termStep_exact (n:Nat):
    termStep n ((List.range n).map canonTerm)=canonTerm n:=by
  cases n with
  | zero=>simp [termStep,canonTerm,tagU,decodeTerm,gnumTerm]
  | succ n=>
    have hd:(n+1)/5<n+1:=Nat.div_lt_self (by omega) (by decide)
    rw [termStep]
    unfold canonTerm
    rw [decodeTerm]
    split
    · rename_i h
      simp [h,tagU,gnumTerm]
    · rename_i h
      split
      · rename_i h'
        simp [h,h']
        split <;> rename_i hv <;> simp [hv,gnumTerm]
      · rename_i h'
        split
        · rename_i h''
          simp only [h,h',h'',if_false,if_true]
          rw [lookup_range _ hd]
          cases decodeTerm ((n+1)/5) <;> rfl
        · rename_i h''
          split
          · rename_i h3
            simp only [h,h',h'',h3,if_false,if_true]
            rw [branch2_range _ _ _ _ (Nat.le_of_lt hd)]
            split
            · rename_i a b hu
              simp only [hu,Option.bind_some]
              unfold map2
              cases decodeTerm a <;> cases decodeTerm b <;> rfl
            · rename_i hu
              simp [hu]
          · rename_i h3
            split
            · rename_i h4
              simp only [h,h',h'',h3,h4,if_false,if_true]
              rw [branch2_range _ _ _ _ (Nat.le_of_lt hd)]
              split
              · rename_i a b hu
                simp only [hu,Option.bind_some]
                unfold map2
                cases decodeTerm a <;> cases decodeTerm b <;> rfl
              · rename_i hu
                simp [hu]
            · rename_i h4
              simp [h,h',h'',h3,h4]


def eqStep (n:Nat):Option Nat:=
  (unpair n).bind (fun ab=>map2 0 (canonTerm ab.1) (canonTerm ab.2))

def formStep (n:Nat) (r:List (Option Nat)):Option Nat:=
  if n%5=0 then eqStep (n/5)
  else if n%5=1 then branch2 1 r (n/5)
  else if n%5=2 then (lookup r (n/5)).map (tagU 2)
  else if n%5=3 then (lookup r (n/5)).map (tagU 3)
  else if n%5=4 then (lookup r (n/5)).map (tagU 4)
  else none


theorem formStep_exact (n:Nat):
    formStep n ((List.range n).map canonForm)=canonForm n:=by
  rw [formStep]
  unfold canonForm
  rw [decodeDF]
  split
  · rename_i h
    try simp only [h,if_true]
    unfold eqStep
    split
    · rename_i a b hu
      simp only [hu,Option.bind_some]
      unfold map2 canonTerm
      cases decodeTerm a <;> cases decodeTerm b <;> rfl
    · rename_i hu
      simp [hu]
  · rename_i h
    have hd:n/5<n:=Nat.div_lt_self (by omega) (by decide)
    split
    · rename_i h1
      simp only [h,h1,if_false,if_true]
      rw [branch2_range _ _ _ _ (Nat.le_of_lt hd)]
      split
      · rename_i a b hu
        simp only [hu,Option.bind_some]
        unfold map2
        cases decodeDF a <;> cases decodeDF b <;> rfl
      · rename_i hu
        simp [hu]
    · rename_i h1
      split
      · rename_i h2
        simp only [h,h1,h2,if_false,if_true]
        rw [lookup_range _ hd]
        cases decodeDF (n/5) <;> rfl
      · rename_i h2
        split
        · rename_i h3
          simp only [h,h1,h2,h3,if_false,if_true]
          rw [lookup_range _ hd]
          cases decodeDF (n/5) <;> rfl
        · rename_i h3
          split
          · rename_i h4
            simp only [h,h1,h2,h3,h4,if_false,if_true]
            rw [lookup_range _ hd]
            cases decodeDF (n/5) <;> rfl
          · rename_i h4
            simp [h,h1,h2,h3,h4]


#print axioms termStep_exact
#print axioms formStep_exact
end ATG.PAResearch.L2685
