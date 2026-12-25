import PaperIVPhysicalPass1090
import PaperIVCoordinateRawParser1088

namespace ATG.PaperIVPhysical1091
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVCoordinate1088 ATG.PaperIVCoordinate1087

/-- Three actual finite-control states, one per unary header. Leave each
unary tally on tape, replacing only its delimiter by a physical mark
cell. After the third delimiter, halt with the head over the untouched
payload. This is a prefix scanner, not a whole raw input validator. -/
def headerTransition (q : Fin 3) (s : Symbol) : Transition 3 :=
  match s with
  | .one => ⟨.running q,.one,.right⟩
  | .zero => if h:q.val+1<3 then
      ⟨.running ⟨q.val+1,h⟩,.mark,.right⟩
    else ⟨.halted .accept,.mark,.right⟩
  | _ => ⟨.halted .reject,s,.stay⟩

def headerMachine : TM 3 := ⟨headerTransition,0⟩

def headerStart (q : Fin 3) (L : List Symbol) (xs : List Bool) : Config 3 :=
  ⟨.running q,tapeAt L (xs.map bitToSymbol)⟩

def markedUnary (n : Nat) : List Symbol := List.replicate n .one ++ [.mark]

theorem step_one (q : Fin 3) (L : List Symbol) (xs : List Bool) :
    step headerMachine (headerStart q L (true::xs))=
      headerStart q (.one::L) xs := by
  cases xs <;> rfl

theorem step_zero (q : Fin 3) (L : List Symbol) (xs : List Bool) :
    step headerMachine (headerStart q L (false::xs))=
      if h:q.val+1<3 then headerStart ⟨q.val+1,h⟩ (.mark::L) xs
      else ⟨.halted .accept,tapeAt (.mark::L) (xs.map bitToSymbol)⟩ := by
  fin_cases q <;> cases xs <;> rfl

theorem step_blank (q : Fin 3) (L : List Symbol) :
    step headerMachine (headerStart q L [])=
      ⟨.halted .reject,tapeAt L []⟩ := by
  rfl

theorem scan_ones (q : Fin 3) (n : Nat) (L : List Symbol) (xs : List Bool) :
    steps headerMachine (headerStart q L (List.replicate n true++xs)) n=
      headerStart q (List.replicate n .one++L) xs := by
  induction n generalizing L with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,show n+1=1+n by omega,
      steps_add,steps_succ,steps_zero,step_one,ih]
    congr 1
    rw [Nat.add_comm 1 n,List.replicate_succ',List.append_assoc]; rfl

theorem scan_header (q : Fin 3) (n : Nat) (L : List Symbol) (xs : List Bool) :
    steps headerMachine (headerStart q L (unary n++xs)) (n+1)=
      if h:q.val+1<3 then headerStart ⟨q.val+1,h⟩ ((markedUnary n).reverse++L) xs
      else ⟨.halted .accept,tapeAt ((markedUnary n).reverse++L) (xs.map bitToSymbol)⟩ := by
  rw [unary,List.append_assoc,steps_succ,scan_ones]
  change step headerMachine (headerStart q (List.replicate n .one++L) (false::xs))=_
  rw [step_zero]
  simp [markedUnary,List.reverse_append,List.append_assoc]

theorem init_eq (xs : List Bool) :
    initConfig headerMachine xs=headerStart 0 [] xs := by
  cases xs <;> rfl

theorem scan_three_headers (N k s : Nat) (xs : List Bool) :
    steps headerMachine (initConfig headerMachine (unary N++unary k++unary s++xs))
      (N+k+s+3)=
      ⟨.halted .accept,tapeAt (markedUnary N++markedUnary k++markedUnary s).reverse
         (xs.map bitToSymbol)⟩ := by
  rw [init_eq,show N+k+s+3=(N+1)+(k+1)+(s+1) by omega,
    steps_add headerMachine _ ((N+1)+(k+1)) (s+1),
    steps_add headerMachine _ (N+1) (k+1),List.append_assoc,List.append_assoc,scan_header]
  simp only [Fin.val_zero,show 0+1<3 by decide,dif_pos]
  rw [scan_header]
  simp only [show (⟨1,by decide⟩ : Fin 3).val+1<3 by decide,dif_pos]
  rw [scan_header]
  simp [markedUnary,List.reverse_append,List.append_assoc]

#print axioms scan_ones
#print axioms scan_header
#print axioms scan_three_headers
end ATG.PaperIVPhysical1091
