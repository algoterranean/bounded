import PaperI
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMCodecTotal
open PaperI.Native

/-- Shape-only codecs in the exact packed trace are complete on every
bitstring of their written dimension. Semantic checks (one-hot rows,
rank and transition) are deliberately separate. -/
def TotalSize {α:Type} (A:Codec α):Prop :=
    ∀ w:Bits,w.length=A.size → ∃ a,A.decode w=some a

theorem bits_total (n:Nat):TotalSize (bitsCodec n):=by
  intro w h
  exact ⟨w,by simp [bitsCodec] at *;simp [h]⟩

theorem nil_total (α:Type):TotalSize (nilCodec α):=by
  intro w h
  have he:w=[]:=List.length_eq_zero_iff.mp h
  subst w
  exact ⟨[],rfl⟩

theorem pair_total {α β:Type} (A:Codec α) (B:Codec β)
    (ha:TotalSize A) (hb:TotalSize B):TotalSize (pairCodec A B):=by
  intro w h
  change w.length=A.size+B.size at h
  have ht:(w.take A.size).length=A.size:=by simp [List.length_take,Nat.min_eq_left (by omega:A.size≤w.length)]
  have hd:(w.drop A.size).length=B.size:=by simp [List.length_drop,h]
  obtain ⟨a,ha'⟩:=ha _ ht
  obtain ⟨b,hb'⟩:=hb _ hd
  exact ⟨(a,b),by simp [pairCodec,ha',hb',Bind.bind,Option.bind]⟩

theorem cons_total {α:Type} (A:Codec α) (B:Codec (List α))
    (ha:TotalSize A) (hb:TotalSize B):TotalSize (consCodec A B):=by
  intro w h
  change w.length=A.size+B.size at h
  have ht:(w.take A.size).length=A.size:=by simp [List.length_take,Nat.min_eq_left (by omega:A.size≤w.length)]
  have hd:(w.drop A.size).length=B.size:=by simp [List.length_drop,h]
  obtain ⟨a,ha'⟩:=ha _ ht
  obtain ⟨b,hb'⟩:=hb _ hd
  exact ⟨a::b,by simp [consCodec,ha',hb',Bind.bind,Option.bind]⟩

theorem list_total {α:Type} (A:Codec α) (h:TotalSize A) (n:Nat):
    TotalSize (listCodec A n):=by
  induction n with
  | zero=>exact nil_total _
  | succ n ih=>exact cons_total _ _ h ih

theorem iso_total {α β:Type} (A:Codec α) (to:β→α) (back:α→β)
    (hl:∀ a,to (back a)=a) (hr:∀ b,back (to b)=b) (ha:TotalSize A):
    TotalSize (isoCodec A to back hl hr):=by
  intro w h
  obtain ⟨a,h'⟩:=ha w h
  exact ⟨back a,by simp [isoCodec,h']⟩

theorem tuple_total (k:Kind) (q n T:Nat):TotalSize (tupleCodec k q n T):=by
  unfold tupleCodec
  apply pair_total _ _ (bits_total _)
  apply pair_total _ _ (bits_total _)
  apply pair_total _ _ (list_total _ (bits_total _) _)
  apply pair_total _ _ (list_total _ (list_total _ (bits_total _) _) _)
  exact pair_total _ _ (bits_total _) (bits_total _)

theorem wire_total (k:Kind) (q n T:Nat):TotalSize (wireCodec k q n T):=
  iso_total _ _ _ _ _ (tuple_total k q n T)

theorem packed_total (k:Kind) (q n T:Nat):TotalSize (packedCodec k q n T):=
  pair_total _ _ (list_total _ (bits_total _) _) (list_total _ (wire_total k q n T) _)

theorem unpack_shape_exact (k:Kind) (q n T:Nat) (w:Bits):
    (unpackTrace k q n T w).isSome=true ↔
      ∃ raw,unmark w=some raw ∧ raw.length=(packedCodec k q n T).size:=by
  constructor
  · intro h
    unfold unpackTrace at h
    cases hm:unmark w with
    | none=>simp [hm] at h
    | some raw=>
      simp [hm] at h
      obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp h
      obtain ⟨hg,he⟩:=((packedCodec k q n T).exact_decode _ _).mp ha
      exact ⟨raw,rfl,he ▸ ((packedCodec k q n T).encode_size a hg)⟩
  · rintro ⟨raw,hm,hl⟩
    obtain ⟨a,ha⟩:=packed_total k q n T raw hl
    simp [unpackTrace,hm,ha]

/-- List codec physical encoding is the literal concatenation of rows
provided its actual number of rows matches the dimension. -/
theorem list_concat {α:Type} (A:Codec α) (n:Nat) (xs:List α) (h:xs.length=n):
    (listCodec A n).encode xs=(xs.map A.encode).flatten:=by
  induction n generalizing xs with
  | zero=>have h':xs=[]:=List.length_eq_zero_iff.mp h;subst xs;rfl
  | succ n ih=>
    cases xs with
    | nil=>simp at h
    | cons a xs=>
      have hx:xs.length=n:=by simpa using h
      simp [listCodec,consCodec,ih _ hx]

theorem list_slice {α:Type} (A:Codec α) (n:Nat) (xs:List α)
    (h:(listCodec A n).good xs) (i:Nat) (hi:i<n):
    (((listCodec A n).encode xs).drop (i*A.size)).take A.size=
      A.encode (xs[i]'(by have :=(listCodec_good A n xs).mp h;omega)):=by
  obtain ⟨hlen,hgood⟩:=(listCodec_good A n xs).mp h
  induction xs generalizing n i with
  | nil=>simp at hlen;omega
  | cons a xs ih=>
    cases n with
    | zero=>simp at hlen
    | succ n=>
      have ha:A.good a:=hgood _ (by simp)
      have hxs:(listCodec A n).good xs:=(listCodec_good A n xs).mpr
        ⟨by simpa using hlen,fun x hx=>hgood x (by simp [hx])⟩
      cases i with
      | zero=>
        simp only [Nat.zero_mul,List.drop_zero,List.getElem_cons_zero,listCodec,consCodec]
        exact codec_take_append A (listCodec A n) ha
      | succ i=>
        have he:(i+1)*A.size=A.size+i*A.size:=by rw [Nat.succ_mul,Nat.add_comm]
        simp only [listCodec,consCodec,List.getElem_cons_succ]
        rw [he,←List.drop_drop,codec_drop_append A (listCodec A n) ha]
        exact ih n hxs i (by omega) (by simpa using hlen) (fun x hx=>hgood x (by simp [hx]))

#print axioms bits_total
#print axioms pair_total
#print axioms list_total
#print axioms packed_total
#print axioms unpack_shape_exact
#print axioms list_concat
#print axioms list_slice
end ATG.PaperII.PCMCodecTotal
