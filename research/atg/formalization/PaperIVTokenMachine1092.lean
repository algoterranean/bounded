import PaperIVPackReset1091

/-! Actual binary-to-mark decoder. A pair 00 / 01 / 11 denotes
zero / one / mark. Pair 10 and incomplete pairs reject. The native
one-tape machine creates a leading mark and an end mark followed
by a blank isolation cell; it erases raw pairs, appends decoded
symbols, and returns to the leading mark. The blank isolation cell,
not any decoded mark, distinguishes the output from the raw region. -/
namespace ATG.PaperIVToken1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPack1091

inductive Token where
  | zero | one | mark
  deriving DecidableEq

def tokenSym : Token→Symbol
  | .zero=>.zero | .one=>.one | .mark=>.mark
def tokenBits : Token→List Bool
  | .zero=>[false,false] | .one=>[false,true] | .mark=>[true,true]
def encodeTokens (ts : List Token) : List Bool := ts.flatMap tokenBits
def symbols (ts : List Token) : List Symbol := ts.map tokenSym
def fieldTokens (x y : List Bool) : List Token :=
  .mark::(x.map (fun b=>if b then .one else .zero)++
  .mark::(y.map (fun b=>if b then .one else .zero)++[.mark]))

def qInit : Fin 23 := 0
def qMarkL : Fin 23 := 1
def qFindEnd : Fin 23 := 2
def qMakeGap : Fin 23 := 3
def qBackEnd : Fin 23 := 4
def qBackInit : Fin 23 := 5
def qLoop : Fin 23 := 6
def qSkip : Fin 23 := 7
def qData0 : Fin 23 := 8
def qData1 : Fin 23 := 9
def tCode : Token→Nat
  | .zero=>0 | .one=>1 | .mark=>2
def qSeek (t : Token) : Fin 23 := ⟨10+tCode t,by cases t <;> decide⟩
def qGap (t : Token) : Fin 23 := ⟨13+tCode t,by cases t <;> decide⟩
def qOut (t : Token) : Fin 23 := ⟨16+tCode t,by cases t <;> decide⟩
def qRetOut : Fin 23 := 19
def qRetSep : Fin 23 := 20
def qRetRaw : Fin 23 := 21
def qFinish : Fin 23 := 22

def go (q : Fin 23) (s : Symbol) (d : Direction) : Transition 23 := ⟨.running q,s,d⟩
def bad (s : Symbol) : Transition 23 := ⟨.halted .reject,s,.stay⟩
def seek (t : Token) (s : Symbol) : Transition 23 :=
  if s=.mark then go (qGap t) s .right else go (qSeek t) s .right
def gap (t : Token) (s : Symbol) : Transition 23 :=
  if s=.blank then go (qOut t) s .right else bad s
def writeOut (t : Token) (s : Symbol) : Transition 23 :=
  if s=.blank then go qRetOut (tokenSym t) .left else go (qOut t) s .right

def decTransition (q : Fin 23) (s : Symbol) : Transition 23 :=
  match q.val with
  | 0=>go qMarkL s .left
  | 1=>if s=.blank then go qFindEnd .mark .right else bad s
  | 2=>match s with
       | .zero | .one=>go qFindEnd s .right
       | .blank=>go qMakeGap .mark .right
       | .mark=>bad s
  | 3=>if s=.blank then go qBackEnd .blank .left else bad s
  | 4=>if s=.mark then go qBackInit .mark .left else bad s
  | 5=>if s=.mark then go qLoop .mark .stay else go qBackInit s .left
  | 6=>if s=.mark then go qSkip .mark .right else bad s
  | 7=>match s with
       | .blank=>go qSkip .blank .right
       | .zero=>go qData0 .blank .right
       | .one=>go qData1 .blank .right
       | .mark=>go qFinish .mark .right
  | 8=>match s with
       | .zero=>go (qSeek .zero) .blank .right
       | .one=>go (qSeek .one) .blank .right
       | _=>bad s
  | 9=>if s=.one then go (qSeek .mark) .blank .right else bad s
  | 10=>seek .zero s
  | 11=>seek .one s
  | 12=>seek .mark s
  | 13=>gap .zero s
  | 14=>gap .one s
  | 15=>gap .mark s
  | 16=>writeOut .zero s
  | 17=>writeOut .one s
  | 18=>writeOut .mark s
  | 19=>if s=.blank then go qRetSep .blank .left else go qRetOut s .left
  | 20=>if s=.mark then go qRetRaw .mark .left else bad s
  | 21=>if s=.mark then go qLoop .mark .stay else go qRetRaw s .left
  | 22=>if s=.blank then ⟨.halted .accept,.blank,.right⟩ else bad s
  | _=>bad s

def decodeMachine : TM 23 := ⟨decTransition,qInit⟩

theorem token_length (ts : List Token) : (encodeTokens ts).length=2*ts.length := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    change (tokenBits t++encodeTokens ts).length=2*(ts.length+1)
    rw [List.length_append,ih]
    cases t <;> simp [tokenBits,Nat.mul_add] <;> omega
theorem token_nonblank (t : Token) : tokenSym t≠.blank := by cases t <;> decide
theorem sym_length (ts : List Token) : (symbols ts).length=ts.length := by simp [symbols]
theorem fieldSymbols (x y : List Bool) :
    symbols (fieldTokens x y)=.mark::(bits x++.mark::(bits y++[.mark])) := by
  have h (xs : List Bool) :
    List.map tokenSym (xs.map (fun b=>if b then Token.one else Token.zero))=bits xs := by
    rw [List.map_map]
    unfold bits
    congr 1
    funext b
    cases b <;> rfl
  simp only [fieldTokens,symbols,List.map_cons,List.map_append,List.map_nil,h,tokenSym]

theorem seek_tr (t : Token) (s : Symbol) : decodeMachine.transition (qSeek t) s=seek t s := by cases t <;> rfl
theorem gap_tr (t : Token) : decodeMachine.transition (qGap t) .blank=go (qOut t) .blank .right := by cases t <;> rfl
theorem out_tr (t : Token) (s : Symbol) : decodeMachine.transition (qOut t) s=writeOut t s := by cases t <;> rfl

theorem read_token (t : Token) (L R : List Symbol) :
    steps decodeMachine (atRight qSkip L (bits (tokenBits t)++R)) 2 =
      atRight (qSeek t) (.blank::.blank::L) R := by
  cases t <;> cases R <;> rfl

theorem reject_bad_pair (L R : List Symbol) :
    (steps decodeMachine (atRight qSkip L (.one::.zero::R)) 2).state=.halted .reject := by
  cases R <;> rfl
theorem reject_incomplete (L : List Symbol) (a : Bool) :
    (steps decodeMachine (atRight qSkip L [bitToSymbol a]) 2).state=.halted .reject := by
  cases a <;> rfl

#print axioms token_length
#print axioms token_nonblank
#print axioms sym_length
#print axioms fieldSymbols
#print axioms seek_tr
#print axioms gap_tr
#print axioms out_tr
#print axioms read_token
#print axioms reject_bad_pair
#print axioms reject_incomplete
end ATG.PaperIVToken1092
