import R2161
import PaperI
import Clock
namespace R2161
open ATG.BinaryPVFormation R2121 R2153
open PaperI PaperI.Native
set_option maxHeartbeats 1000000
theorem recurrence_capped (b T i:Nat): recurrence b T i=PaperI.capped b T i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>simp [recurrence,PaperI.capped,ih]
def historicalRows (b T n:Nat):List (List Bool):=
  (List.range n).map fun i=>PaperI.Native.oneHot (T+1) (PaperI.capped b T i)
theorem historicalRows_length (b T n:Nat):(historicalRows b T n).length=n:=by simp [historicalRows]
theorem rows_flatten (b T n:Nat):rows b T (T+1) n=(historicalRows b T n).flatten:=by
  induction n with
  | zero=>rfl
  | succ i ih=>
    rw [rows,ih]
    simp [historicalRows,List.range_succ,PaperI.Native.oneHot,recurrence_capped]
theorem historical_encode (T n:Nat)(W:List (List Bool))(h:W.length=n):
    (PaperI.Native.listCodec (PaperI.Native.bitsCodec (T+1)) n).encode W = W.flatten :=by
  induction n generalizing W with
  | zero=>have he:W=[]:=List.length_eq_zero_iff.mp h; subst W; rfl
  | succ n ih=>
    cases W with
    | nil=>simp at h
    | cons w ws =>
      have hws:ws.length=n:=by simp at h; exact h
      change w++(PaperI.Native.listCodec (PaperI.Native.bitsCodec (T+1)) n).encode ws=_
      rw [ih ws hws];rfl
theorem original_packClock_exact (q b y T d:Nat)(hT:1≤T)
    (hq:q.size=d+1)(hy:y.size=T+1):
    numWord (evalCode packCode ![q,b,y,T]) =
      PaperI.Native.packClock T d (historicalRows b T (d+1)) :=by
  rw [packCode_word _ _ _ _ hT,hq,hy,rows_flatten]
  unfold PaperI.Native.packClock PaperI.Native.clockCodec PaperI.Native.mark
  rw [historical_encode T (d+1) _ (historicalRows_length _ _ _)]
theorem original_packClock_length (q b y T d:Nat)(hT:1≤T)
    (hq:q.size=d+1)(hy:y.size=T+1):
    (evalCode packCode ![q,b,y,T]).size=(d+1)*(T+1)+1:=by
  rw [packCode_length _ _ _ _ hT,hq,hy]
theorem original_packClock_accept_iff (q b y T d:Nat)(hb:1≤b)(hT:1≤T)
    (hq:q.size=d+1)(hy:y.size=T+1):
    PaperI.Native.checkPackedClock b T d (numWord (evalCode packCode ![q,b,y,T]))=true ↔ T≤b^d :=by
  constructor
  · exact PaperI.Native.packedClock_sound hb hT
  · intro h
    rw [original_packClock_exact q b y T d hT hq hy]
    have he : PaperI.Native.packClock T d (historicalRows b T (d+1))=ROOT2151.makePaidClock b T d:=by
      simp [ROOT2151.makePaidClock,historicalRows,List.map_map,Function.comp_def]
    rw [he]
    exact ROOT2151.makePaidClock_accept b T d hT ((PaperI.capped_clock_iff b T d hb hT).mpr h)
#print axioms original_packClock_accept_iff
#eval ([(1,2,2,1,0),(3,2,2,1,1),(3,2,4,2,1),(7,2,4,2,2)] :
    List (Nat×Nat×Nat×Nat×Nat)).all fun (q,b,y,T,d)=>
      let w:=numWord (evalCode packCode ![q,b,y,T])
      w==PaperI.Native.packClock T d (historicalRows b T (d+1)) &&
      PaperI.Native.checkPackedClock b T d w
#print axioms recurrence_capped
#print axioms rows_flatten
#print axioms historical_encode
#print axioms original_packClock_exact
#print axioms original_packClock_length
end R2161
