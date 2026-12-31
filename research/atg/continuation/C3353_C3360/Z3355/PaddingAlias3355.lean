import OpenPad3347
import BinaryPVFOL
import Cobham3014
namespace ATG.PaperII.PaddingAlias3355
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVCut
open ATG.CanonicalStrings
open ATG.PaperII.OpenPad3347
set_option maxHeartbeats 2000000

/-- The paid argument is the length of the actual canonical finite-set
word A, NOT the numeric value encoded by A. The compiler never allocates
exponential output merely because A has a large numerical value. -/
def countPaid (A:Nat):Nat:=A.bits.length
def padNum (x:Args 2):Nat:=decodeBits (padRaw (x 0).bits (countPaid (x 1)))
def liftNum (x:Args 3):Nat:=decodeBits (liftRaw (x 0).bits (x 2).bits (countPaid (x 1)))
def projectNum (x:Args 2):Nat:=decodeBits (projectRaw (x 0).bits (x 1).bits)
def valNum (x:Args 2):Nat:=if RawParser.verify (x 0).bits (x 1).bits then 1 else 0
def validNum(x:Args 1):Nat:=if (RawParser.parse (x 0).bits).isSome then 1 else 0
def lenNum(x:Args 1):Nat:=(x 0).bits.length

theorem pad_canon(F:Word)(k:Nat):Canon (padRaw F k):=by
  unfold padRaw
  split <;> simp [Canon,encodeCNF]

theorem lift_canon(F w:Word)(k:Nat):Canon (liftRaw F w k):=by
  unfold liftRaw
  split <;> simp [Canon]

theorem project_canon(F w:Word):Canon (projectRaw F w):=by
  unfold projectRaw
  split <;> simp [Canon]

theorem numeric_pad_exact(F A:Nat):(padNum ![F,A]).bits=padRaw F.bits (countPaid A):=
  decode_canon_bits _ (pad_canon _ _)

theorem numeric_lift_exact(F A w:Nat):(liftNum ![F,A,w]).bits=liftRaw F.bits w.bits (countPaid A):=
  decode_canon_bits _ (lift_canon _ _ _)

theorem numeric_project_exact(F w:Nat):(projectNum ![F,w]).bits=projectRaw F.bits w.bits:=
  decode_canon_bits _ (project_canon _ _)

theorem numeric_lift_open(F A w:Nat)(h:valNum ![F,w]=1):
    valNum ![padNum ![F,A],liftNum ![F,A,w]]=1:=by
  unfold valNum at h ⊢
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at h ⊢
  simp only [numeric_pad_exact,numeric_lift_exact]
  have hv:RawParser.verify F.bits w.bits=true:=by
    cases hh:RawParser.verify F.bits w.bits <;> simp_all
  simp [padLiftRaw _ _ _ hv]

theorem numeric_project_open(F A w:Nat)(h:valNum ![padNum ![F,A],w]=1):
    valNum ![F,projectNum ![F,w]]=1:=by
  unfold valNum at h ⊢
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at h ⊢
  simp only [numeric_pad_exact] at h
  simp only [numeric_project_exact]
  have hv:RawParser.verify (padRaw F.bits (countPaid A)) w.bits=true:=by
    cases hh:RawParser.verify (padRaw F.bits (countPaid A)) w.bits <;> simp_all
  simp [padProjectRaw _ _ _ hv]

theorem numeric_pad_length(F A:Nat)(h:validNum ![F]=1):
    (padNum ![F,A]).bits.length=F.bits.length+24*A.bits.length:=by
  rw [numeric_pad_exact]
  have hv:(RawParser.parse F.bits).isSome=true:=by
    unfold validNum at h
    simp only [Matrix.cons_val_zero] at h
    cases hh:(RawParser.parse F.bits).isSome <;> simp_all
  exact padRawLength _ _ hv

/-- The actual formed numeric symbols. Standard FP algorithms for parsing,
appending a paid list, width and bit slicing have standard Cobham
derivations by classical completeness. We make that external theorem's
input explicit, and verify here the exact object-language transfer. -/
structure PadSymbols where
  pad : Code 2
  lift : Code 3
  project : Code 2
  val : Code 2
  valid : Code 1
  len : Code 1
  padEq:∀x,evalCode pad x=padNum x
  liftEq:∀x,evalCode lift x=liftNum x
  projectEq:∀x,evalCode project x=projectNum x
  valEq:∀x,evalCode val x=valNum x
  validEq:∀x,evalCode valid x=validNum x
  lenEq:∀x,evalCode len x=lenNum x

theorem padSymbols_of_cobham
    (hP:A3014.Cobham padNum)(hL:A3014.Cobham liftNum)
    (hR:A3014.Cobham projectNum)(hV:A3014.Cobham valNum)
    (hG:A3014.Cobham validNum)(hN:A3014.Cobham lenNum):
    Nonempty PadSymbols:=by
  obtain ⟨p,hp⟩:=A3014.cobham_code hP
  obtain ⟨l,hl⟩:=A3014.cobham_code hL
  obtain ⟨r,hr⟩:=A3014.cobham_code hR
  obtain ⟨v,hv⟩:=A3014.cobham_code hV
  obtain ⟨g,hg⟩:=A3014.cobham_code hG
  obtain ⟨n,hn⟩:=A3014.cobham_code hN
  exact ⟨⟨p,l,r,v,g,n,hp,hl,hr,hv,hg,hn⟩⟩

def numTerm {n:Nat} : Nat→Term n
  | 0=>.app .zero (fun i=>Fin.elim0 i)
  | m+1=>.app .succ (fun _=>numTerm m)

theorem numTerm_eval {n:Nat}(x:Args n)(m:Nat):evalTerm (numTerm m) x=m:=by
  induction m with
  | zero=>rfl
  | succ m ih=>simp [numTerm,evalTerm,evalCode,ih]

def valTerm (S:PadSymbols){n:Nat}(f w:Term n):Term n:=.app S.val ![f,w]
def padTerm (S:PadSymbols){n:Nat}(f a:Term n):Term n:=.app S.pad ![f,a]
def liftTerm (S:PadSymbols){n:Nat}(f a w:Term n):Term n:=.app S.lift ![f,a,w]
def projectTerm (S:PadSymbols){n:Nat}(f w:Term n):Term n:=.app S.project ![f,w]

def liftOpen (S:PadSymbols):OpenFormula 3 :=
  .imp (.eq (valTerm S (.var 0) (.var 2)) (numTerm 1))
    (.eq (valTerm S (padTerm S (.var 0) (.var 1)) (liftTerm S (.var 0) (.var 1) (.var 2))) (numTerm 1))
def projectOpen (S:PadSymbols):OpenFormula 3 :=
  .imp (.eq (valTerm S (padTerm S (.var 0) (.var 1)) (.var 2)) (numTerm 1))
    (.eq (valTerm S (.var 0) (projectTerm S (.var 0) (.var 2))) (numTerm 1))

theorem eval_pair {n:Nat}(x:Args n)(a b:Term n):
    (fun j=>evalTerm (![a,b] j) x)=![evalTerm a x,evalTerm b x]:=by
  funext j
  rcases j with ⟨j,hj⟩
  have h:j=0∨j=1:=by omega
  rcases h with rfl|rfl<;>rfl

theorem eval_triple {n:Nat}(x:Args n)(a b c:Term n):
    (fun j=>evalTerm (![a,b,c] j) x)=![evalTerm a x,evalTerm b x,evalTerm c x]:=by
  funext j
  rcases j with ⟨j,hj⟩
  have h:j=0∨j=1∨j=2:=by omega
  rcases h with rfl|rfl|rfl<;>rfl

theorem liftOpen_true(S:PadSymbols)(x:Args 3):standardEval x (liftOpen S):=by
  unfold liftOpen valTerm padTerm liftTerm
  simp only [standardEval,numTerm_eval,evalTerm,eval_pair,eval_triple,S.valEq,S.padEq,S.liftEq]
  exact numeric_lift_open (x 0) (x 1) (x 2)

theorem projectOpen_true(S:PadSymbols)(x:Args 3):standardEval x (projectOpen S):=by
  unfold projectOpen valTerm padTerm projectTerm
  simp only [standardEval,numTerm_eval,evalTerm,eval_pair,eval_triple,S.valEq,S.padEq,S.projectEq]
  exact numeric_project_open (x 0) (x 1) (x 2)

def TrueOpenFP(M:Structure):Prop:=
  ∀{n:Nat}(p:OpenFormula n),(∀ x:Args n,standardEval x p)→∀x:Env M n,Holds M x (embedOpen p)

def ModelOne(M:Structure):M.Carrier:=M.func .succ (fun _=>M.func .zero (fun i=>Fin.elim0 i))
def ModelVal(M:Structure)(S:PadSymbols)(f w:M.Carrier):Prop:=M.func S.val ![f,w]=ModelOne M
def ModelPad(M:Structure)(S:PadSymbols)(f a:M.Carrier):M.Carrier:=M.func S.pad ![f,a]

theorem value_one(M:Structure){n:Nat}(x:Env M n):value M (numTerm 1) x=ModelOne M:=by
  unfold ModelOne
  change M.func .succ (fun _=>M.func .zero (fun i=>value M (Fin.elim0 i) x))=_
  congr 1
  funext j
  congr 1
  funext i;exact Fin.elim0 i

theorem value_pair(M:Structure){n:Nat}(x:Env M n)(a b:Term n):
    (fun j=>value M (![a,b] j) x)=![value M a x,value M b x]:=by
  funext j
  rcases j with ⟨j,hj⟩
  have h:j=0∨j=1:=by omega
  rcases h with rfl|rfl<;>rfl

theorem value_triple(M:Structure){n:Nat}(x:Env M n)(a b c:Term n):
    (fun j=>value M (![a,b,c] j) x)=![value M a x,value M b x,value M c x]:=by
  funext j
  rcases j with ⟨j,hj⟩
  have h:j=0∨j=1∨j=2:=by omega
  rcases h with rfl|rfl|rfl<;>rfl

theorem model_pad_lift(M:Structure)(hU:TrueOpenFP M)(S:PadSymbols)(f a w:M.Carrier)
    (h:ModelVal M S f w):ModelVal M S (ModelPad M S f a) (M.func S.lift ![f,a,w]):=by
  have ho:=hU (liftOpen S) (liftOpen_true S) ![f,a,w]
  unfold liftOpen valTerm padTerm liftTerm at ho
  simp only [embedOpen,Holds,value_one,value,value_pair,value_triple] at ho
  exact ho h

theorem model_pad_project(M:Structure)(hU:TrueOpenFP M)(S:PadSymbols)(f a w:M.Carrier)
    (h:ModelVal M S (ModelPad M S f a) w):ModelVal M S f (M.func S.project ![f,w]):=by
  have ho:=hU (projectOpen S) (projectOpen_true S) ![f,a,w]
  unfold projectOpen valTerm padTerm projectTerm at ho
  simp only [embedOpen,Holds,value_one,value,value_pair,value_triple] at ho
  exact ho h

theorem model_sat_pad(M:Structure)(hU:TrueOpenFP M)(S:PadSymbols)(f a:M.Carrier):
    (∃w,ModelVal M S (ModelPad M S f a) w)↔∃w,ModelVal M S f w:=by
  constructor
  · rintro ⟨w,h⟩;exact ⟨_,model_pad_project M hU S f a w h⟩
  · rintro ⟨w,h⟩;exact ⟨_,model_pad_lift M hU S f a w h⟩

#print axioms numeric_pad_exact
#print axioms numeric_lift_exact
#print axioms numeric_project_exact
#print axioms numeric_lift_open
#print axioms numeric_project_open
#print axioms numeric_pad_length
#print axioms padSymbols_of_cobham
#print axioms numTerm_eval
#print axioms liftOpen_true
#print axioms projectOpen_true
#print axioms model_pad_lift
#print axioms model_pad_project
#print axioms model_sat_pad
end ATG.PaperII.PaddingAlias3355
