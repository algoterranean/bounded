import Packet2966
import PaperIIConePack
namespace A2982
open A2966
open ATG.PaperII (Word)
open ATG.PaperII.ConePack

def rowWord (r:Wire):Word := encode [r.state,r.left,r.head,r.right]
def parseRow (w:Word):Option Wire :=
  match decode w with
  | some [s,l,h,r]=>some ⟨s,l,h,r⟩
  | _=>none

theorem row_roundtrip (r:Wire):parseRow (rowWord r)=some r := by
  cases r
  simp [parseRow,rowWord,decode_complete]

def rowList (rs:List Wire):Word := encode (rs.map rowWord)
def rowsLoop : List Word → Option (List Wire)
| []=>some []
| w::ws=>do
  let r ← parseRow w
  let rs ← rowsLoop ws
  pure (r::rs)
def parseRows (w:Word):Option (List Wire) := do
  let ws ← decode w
  rowsLoop ws

theorem parseRows_roundtrip (rs:List Wire):parseRows (rowList rs)=some rs := by
  unfold parseRows rowList
  rw [decode_complete]
  simp only [Bind.bind,Option.bind]
  induction rs with
  | nil=>rfl
  | cons r rs ih=>simp [rowsLoop,row_roundtrip,ih]

def certWord (c:OrdinaryCert):Word :=
  encode [unaryBits c.elapsed,unaryBits c.degree,[c.yes],rowList c.rows,c.clock,c.assignment]

def parseCert (w:Word):Option OrdinaryCert :=
  match decode w with
  | some [t,d,[v],rs,k,a]=>do
    if !(t.all id && d.all id) then none else
      let rows ← parseRows rs
      pure ⟨t.length,d.length,v,rows,k,a⟩
  | _=>none

theorem cert_roundtrip (c:OrdinaryCert):parseCert (certWord c)=some c := by
  cases c
  simp [certWord,parseCert,decode_complete,unaryBits,parseRows_roundtrip]

def checkWordQ (E F u challenge z:Word):Bool :=
  match parseCert z with
  | some c=>checkOrdinaryQ E F u challenge c
  | none=>false

theorem check_word_roundtrip (E F u challenge:Word)(c:OrdinaryCert):
    checkWordQ E F u challenge (certWord c)=checkOrdinaryQ E F u challenge c := by
  simp [checkWordQ,cert_roundtrip]

theorem row_size (r:Wire):(rowWord r).length=
    2*(r.state.length+r.left.length+r.head.length+r.right.length)+9:=by
  rw [rowWord,encode_exact]
  simp
  omega

theorem cert_size (c:OrdinaryCert):(certWord c).length=
    2*(c.elapsed+c.degree+1+(rowList c.rows).length+c.clock.length+c.assignment.length)+13:=by
  rw [certWord,encode_exact]
  simp [unaryBits]
  omega

#print axioms row_roundtrip
#print axioms parseRows_roundtrip
#print axioms cert_roundtrip
#print axioms check_word_roundtrip
#print axioms row_size
#print axioms cert_size
end A2982
