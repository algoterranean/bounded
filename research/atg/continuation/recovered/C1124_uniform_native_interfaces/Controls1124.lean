import UniformNative1124
open PaperI.Native UniformNative1124

-- Native serialized complete table, including leading unary q and high marker.
def constCode (k : Kind) (q dest : Nat) (actions : List Nat) : Bits :=
 mark (List.replicate q true ++ [false] ++
   (List.replicate (q*scans k) (beBits (width q) dest ++ actions.flatMap (beBits 2))).flatten)

def testWords : List Bits := [[],[true],[false],[true,false],[false,true],
  [true,true,false,true],[true,true,true]]

def validCases : List (Kind × Bits) :=
 (([Kind.search, Kind.decision]).flatMap fun k =>
   ([1,2,3].flatMap fun q =>
     ([0,q,q+1].map fun dest =>
       (k,constCode k q dest (if k=.search then [1,2,2,0,2,2] else [1,2,0,1,2,2,0,2,1,0,2])))))

def cases : List (Kind × Bits) :=
 validCases ++ ([Kind.search,Kind.decision].flatMap fun k => testWords.map fun E => (k,E))

def oneControl (k : Kind) (E F : Bits) (T : Nat) : Bool :=
 let Z := packed k E F T
 let q := codeQ (traceMachine k E)
 checkPackedTrace k E (mark F) T Z &&
 (unpackTrace k q F.length T Z == some (rankRows q,wire k E F T)) &&
 (decodeList (decodeWire k q F.length T) (wire k E F T) == some (rows k E F T)) &&
 decide (Z.length ≤ 21*(E.length+(mark F).length+T+4)^2) &&
 (if (parseMarked k E).isNone then
  decide (rows k E F T = List.replicate (T+1) (initial k (traceMachine k E) T))
  else true)

def traceControls : List Bool :=
 (cases.filter (fun (k,E) => k=.search || E.length<1000)).flatMap fun (k,E) =>
  [[],[true,false]].flatMap fun F => (List.range 3).map fun T => oneControl k E F T

def termControls : List Bool :=
 [1].flatMap fun q => [q,q+1].flatMap fun d => [([]:Bits)].flatMap fun F =>
  (List.range 1).map fun z =>
   let E := constCode .decision q d [1,2,0,1,2,2,0,2,1,0,2]
   let T := z+1
   terminalTime E F T == 1 && checkPackedTrace .decision E (mark F) 1 (packed .decision E F 1) &&
    checkPackedClock (F.length+2) 1 1 (clock (F.length+2) 1 1)

def clockControls : List Bool :=
 (List.range 7).flatMap fun b' => (List.range 6).flatMap fun d =>
  (List.range 15).map fun τ' =>
   let b := b'+1
   let τ := τ'+1
   checkPackedClock b τ d (clock b τ d) == decide (τ≤b^d)

def tally (xs : List Bool) : Nat × Nat := (xs.length,(xs.filter id).length)
set_option maxRecDepth 100000 in
#eval tally traceControls
set_option maxRecDepth 100000 in
#eval tally termControls
#eval tally clockControls
