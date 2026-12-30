import Std
namespace AnchorTag2670
abbrev Word := List Bool

def header (t : Nat) (payload : Word) : Word := List.replicate t true ++ false :: payload

def readHeader (n : Nat) (w : Word) : Word :=
  let t := (w.takeWhile id).length
  w.take ((n+1)*t+1)

def bin : Word → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2*bin bs

def readPositions (n : Nat) (h : Word) : List Nat :=
  let t := (h.takeWhile id).length
  (List.range n).map fun i => bin ((h.drop (t+1+i*t)).take t)

def extract (ps : List Nat) (w : Word) : Word := ps.map fun i => w[i]?.getD false

def decoder (n : Nat) (w : Word) : Word := extract (readPositions n (readHeader n w)) w

theorem header_read (n t : Nat) (body rest : Word) (h : body.length=n*t) :
    readHeader n (header t body ++ rest) = header t body := by
  have ht : ((header t body ++ rest).takeWhile id).length=t := by
    simp [header,List.append_assoc]
  have hh : (header t body).length=(n+1)*t+1 := by
    simp [header,h,Nat.add_mul];omega
  unfold readHeader
  rw [ht]
  dsimp
  rw [←hh,List.take_left]

theorem extract_append (ps : List Nat) (w z : Word) (h : ∀ i∈ps,i<w.length) :
    extract ps (w++z)=extract ps w := by
  unfold extract
  apply List.map_congr_left
  intro i hi
  rw [List.getElem?_append_left (h i hi)]

theorem decoded_layout (n t : Nat) (body rest : Word) (h : body.length=n*t) :
    decoder n (header t body ++ rest) =
      extract (readPositions n (header t body)) (header t body ++ rest) := by
  unfold decoder
  rw [header_read _ _ _ _ h]

theorem decoder_prefix_stable (n t : Nat) (body rest extra : Word)
    (h : body.length=n*t) (hp : ∀ i∈readPositions n (header t body),i<(header t body++rest).length) :
    decoder n ((header t body++rest)++extra)=decoder n (header t body++rest) := by
  rw [List.append_assoc,decoded_layout _ _ _ _ h, decoded_layout _ _ _ _ h,←List.append_assoc]
  exact extract_append _ _ _ hp

theorem readPositions_length (n : Nat) (h : Word) : (readPositions n h).length=n := by
  simp [readPositions]

#print axioms header_read
#print axioms extract_append
#print axioms decoded_layout
#print axioms decoder_prefix_stable
#print axioms readPositions_length
end AnchorTag2670
