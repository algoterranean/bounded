import Std
namespace A2974.PaidCodec
abbrev Word := List Bool
-- Literal marker-safe frame; exactly the historical pair bit format.
def pairEncode (F a : Word) : Word :=
  List.replicate F.length true ++ [false] ++ F ++ a ++ [true]
def stripMarker (w:Word):Option Word :=
  match w.reverse with
  | true::rest=>some rest.reverse
  | _=>none
def readUnaryHeader : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0,rest)
  | true :: rest => (readUnaryHeader rest).map (fun (n,w) => (n+1,w))
def readPair (w : Word) : Option (Word × Word) := do
  let raw ← stripMarker w
  let (n,tail) ← readUnaryHeader raw
  if n≤tail.length then some (tail.take n,tail.drop n) else none
theorem header (n:Nat)(w:Word):readUnaryHeader (List.replicate n true ++ (false :: w))=some (n,w):=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [List.replicate_succ,readUnaryHeader,ih]
theorem strip_sound {w raw:Word}(h:stripMarker w=some raw):w=raw++[true]:=by
  unfold stripMarker at h
  cases hr:w.reverse with
  | nil=>simp [hr] at h
  | cons b rest=>
    cases b
    · simp [hr] at h
    · simp [hr] at h
      have he:=congrArg List.reverse hr
      simpa [h] using he
theorem header_sound {w:Word}{n:Nat}{r:Word}(h:readUnaryHeader w=some (n,r)):
    w=List.replicate n true++(false::r):=by
  induction w generalizing n r with
  | nil=>simp [readUnaryHeader] at h
  | cons b w ih=>
    cases b
    · simp [readUnaryHeader] at h
      obtain ⟨rfl,rfl⟩:=h
      rfl
    · simp only [readUnaryHeader] at h
      cases hh:readUnaryHeader w with
      | none=>simp [hh] at h
      | some p=>
        obtain ⟨k,v⟩:=p
        simp [hh] at h
        obtain ⟨rfl,rfl⟩:=h
        rw [ih hh,List.replicate_succ]
        rfl
theorem pair_sound {w a b:Word}(h:readPair w=some (a,b)):pairEncode a b=w:=by
  unfold readPair at h
  cases hs:stripMarker w with
  | none=>simp [hs,Bind.bind,Option.bind] at h
  | some raw=>
    cases hu:readUnaryHeader raw with
    | none=>simp [hs,hu,Bind.bind,Option.bind] at h
    | some p=>
      obtain ⟨n,tail⟩:=p
      simp [hs,hu,Bind.bind,Option.bind] at h
      obtain ⟨hn,ha,hb⟩:=h
      subst a b
      have he:=strip_sound hs
      rw [header_sound hu] at he
      rw [he]
      unfold pairEncode
      simp [Nat.min_eq_left hn,List.take_append_drop,List.append_assoc]
theorem pair_read (a b:Word):readPair (pairEncode a b)=some (a,b):=by
  simp [readPair,pairEncode,stripMarker,List.reverse_append,List.append_assoc,header,Bind.bind,Option.bind]
def encode : List Word → Word
| []=>[true]
| w::ws=>pairEncode w (encode ws)
def readFuel : Nat → Word → Option (List Word)
| 0,_=>none
| n+1,w=>if w=[true] then some [] else do
  let (a,tail)←readPair w
  let ws←readFuel n tail
  pure (a::ws)
def decode (w:Word):Option (List Word):=readFuel w.length w
theorem size_cons (w:Word)(ws:List Word):(encode (w::ws)).length=2*w.length+(encode ws).length+2:=by
  simp [encode,pairEncode];omega
theorem size (ws:List Word):(encode ws).length=2*(ws.map List.length).sum+2*ws.length+1:=by
  induction ws with
  | nil=>rfl
  | cons w ws ih=>rw [size_cons,ih];simp;omega
theorem fuel_complete (ws:List Word)(n:Nat)(hn:ws.length<n):readFuel n (encode ws)=some ws:=by
  induction ws generalizing n with
  | nil=>cases n <;> simp_all [readFuel,encode]
  | cons w ws ih=>
    cases n with
    | zero=>simp at hn
    | succ n=>
      have he:encode (w::ws)≠[true]:=by
        intro h;have h':=(congrArg List.length h);rw [size_cons] at h';simp at h'
      rw [readFuel,if_neg he,encode,pair_read]
      simp [ih n (by simp at hn;omega)]
theorem decode_complete (ws:List Word):decode (encode ws)=some ws:=by
  apply fuel_complete
  rw [size];omega

theorem fuel_sound (n:Nat)(w:Word)(ws:List Word)(h:readFuel n w=some ws):encode ws=w:=by
  induction n generalizing w ws with
  | zero=>simp [readFuel] at h
  | succ n ih=>
    unfold readFuel at h
    split at h
    · rename_i he
      cases h
      simpa [encode] using he.symm
    · cases hp:readPair w with
      | none=>simp [hp] at h
      | some p=>
        obtain ⟨a,tail⟩:=p
        simp only [hp] at h
        cases ht:readFuel n tail with
        | none=>simp [ht] at h
        | some zs=>
          simp [ht] at h
          subst ws
          rw [encode,ih tail zs ht,pair_sound hp]
theorem decode_sound (w:Word)(ws:List Word)(h:decode w=some ws):encode ws=w:=
  fuel_sound _ _ _ h

-- A certificate wrapper independent of its row semantics. Actual typed
-- OrdinaryCert's six fields are exactly the instance used in Frame2974.
def packet (t d:Nat)(v:Bool)(r k a:Word):Word :=
  encode [List.replicate t true,List.replicate d true,[v],r,k,a]
def inspect (w:Word):Option (Nat×Nat×Bool×Word×Word×Word) :=
  match decode w with
  | some [t,d,[v],r,k,a] =>
    if t.all id && d.all id then some (t.length,d.length,v,r,k,a) else none
  | _=>none
theorem packet_exact (t d:Nat)(v:Bool)(r k a:Word):
    inspect (packet t d v r k a)=some (t,d,v,r,k,a):=by
  simp [inspect,packet,decode_complete]
theorem packet_size (t d:Nat)(v:Bool)(r k a:Word):
    (packet t d v r k a).length=2*(t+d+1+r.length+k.length+a.length)+13:=by
  rw [packet,size];simp;omega
#print axioms decode_complete
#print axioms decode_sound
#print axioms packet_exact
#print axioms packet_size
end A2974.PaidCodec
