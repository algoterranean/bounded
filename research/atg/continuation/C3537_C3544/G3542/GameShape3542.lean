import FlatMatrix3534

namespace G3510
open G3446 G3494 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVLiteralGrammar
open ATG.TwoSorted ATG.BinaryPVConcreteBridge ATG.StandardV0
open PaperI.ActualDecisionSyntax PaperI.RankFormula
noncomputable section
set_option maxHeartbeats 4000000

-- Exact map sequence of the closed normalized literal formula:
-- E,d,q0,b0,R,F,w,t,q,b,n,Z,K,a.
def nBindPair {n:Nat}(x:Map n×Map n):Map (n+1)×Map (n+1):=(bindMap x.1,liftMap x.2)
def sBindPair {n:Nat}(x:Map n×Map n):Map (n+1)×Map (n+1):=(liftMap x.1,bindMap x.2)
def maps0 : Map 0×Map 0:=(fun _=>z,fun _=>z)
def maps1 : Map 1×Map 1:=sBindPair maps0
def maps2 : Map 2×Map 2:=nBindPair maps1
def maps3 : Map 3×Map 3:=nBindPair maps2
def maps4 : Map 4×Map 4:=nBindPair maps3
def maps5 : Map 5×Map 5:=sBindPair maps4
def maps6 : Map 6×Map 6:=sBindPair maps5
def maps7 : Map 7×Map 7:=sBindPair maps6
def maps8 : Map 8×Map 8:=nBindPair maps7
def maps9 : Map 9×Map 9:=nBindPair maps8
def maps10 : Map 10×Map 10:=nBindPair maps9
def maps11 : Map 11×Map 11:=nBindPair maps10
def maps12 : Map 12×Map 12:=sBindPair maps11
def maps13 : Map 13×Map 13:=sBindPair maps12
def maps14 : Map 14×Map 14:=sBindPair maps13
def flatAtom:OpenFormula 14:=normTester maps14.1 maps14.2 flatMatrix

theorem flat_shape:
    NormalizedFlatD=.some (.some (.some (.some (.some (.all (.all (.some (.some (.some (.some (.some (.some (.some (embedOpen flatAtom)))))))))))))):=rfl

theorem simplePairN {n:Nat}{m:Map n×Map n}(h:simpleMap m.1∧simpleMap m.2):
    simpleMap (nBindPair m).1∧simpleMap (nBindPair m).2:=
  ⟨simpleBind h.1,simpleLift h.2⟩
theorem simplePairS {n:Nat}{m:Map n×Map n}(h:simpleMap m.1∧simpleMap m.2):
    simpleMap (sBindPair m).1∧simpleMap (sBindPair m).2:=
  ⟨simpleLift h.1,simpleBind h.2⟩
theorem maps14_simple:simpleMap maps14.1∧simpleMap maps14.2:=by
  apply simplePairS
  apply simplePairS
  apply simplePairS
  apply simplePairN
  apply simplePairN
  apply simplePairN
  apply simplePairN
  apply simplePairS
  apply simplePairS
  apply simplePairS
  apply simplePairN
  apply simplePairN
  apply simplePairN
  apply simplePairS
  exact ⟨fun _=>Or.inl rfl,fun _=>Or.inl rfl⟩

structure Lead where
  E : Nat
  D : Nat
  Q0 : Nat
  B0 : Nat
  R : Nat
structure Challenge where
  F : Nat
  w : Nat
structure Reply where
  T : Nat
  Q : Nat
  B : Nat
  N : Nat
  Z : Nat
  K : Nat
  a : Nat

def gameEnv (l:Lead)(c:Challenge)(r:Reply):Args 14:=
  extend r.a (extend r.K (extend r.Z (extend r.N (extend r.B (extend r.Q (extend r.T (extend c.w (extend c.F (extend l.R (extend l.B0 (extend l.Q0 (extend l.D (extend l.E (Fin.elim0))))))))))))))

def Game (l:Lead)(c:Challenge)(r:Reply):Prop:=standardEval (gameEnv l c r) flatAtom
theorem std_UOpen:UOpen standardStructure:=by
  intro n q h x;exact (standard_open q x).mpr (h x)

theorem nEnv_game (l:Lead)(c:Challenge)(r:Reply):
    nEnv standardBridge (gameEnv l c r) maps14.1=
      flatN stdCanonical l.D.size l.Q0.size l.B0.size r.T.size r.Q.size r.B.size r.N.size (nEnv standardBridge Fin.elim0 maps0.1):=by
  simp only [gameEnv,maps14,maps13,maps12,maps11,maps10,maps9,maps8,maps7,maps6,maps5,maps4,maps3,maps2,maps1,
    nBindPair,sBindPair,flatN]
  simp only [n_lift standardBridge,n_bind standardBridge]
  rfl

theorem sEnv_game (l:Lead)(c:Challenge)(r:Reply):
    sEnv standardBridge (gameEnv l c r) maps14.2=
      flatS stdCanonical (stdStr l.E) (stdStr l.R) (stdStr c.F) (stdStr c.w) (stdStr r.Z) (stdStr r.K) (stdStr r.a) (sEnv standardBridge Fin.elim0 maps0.2):=by
  simp only [gameEnv,maps14,maps13,maps12,maps11,maps10,maps9,maps8,maps7,maps6,maps5,maps4,maps3,maps2,maps1,
    nBindPair,sBindPair,flatS]
  simp only [s_lift standardBridge,s_bind standardBridge]
  rfl

theorem game_exact (l:Lead)(c:Challenge)(r:Reply):
    Game l c r↔
      Eval stdCanonical
        (flatN stdCanonical l.D.size l.Q0.size l.B0.size r.T.size r.Q.size r.B.size r.N.size (nEnv standardBridge Fin.elim0 maps0.1))
        (flatS stdCanonical (stdStr l.E) (stdStr l.R) (stdStr c.F) (stdStr c.w) (stdStr r.Z) (stdStr r.K) (stdStr r.a) (sEnv standardBridge Fin.elim0 maps0.2))
        flatMatrix:=by
  unfold Game flatAtom
  rw [←standard_open,normTester_exact std_UOpen (UOpen_smallFacts std_UOpen) _ _ _ maps14_simple.1 maps14_simple.2,
    bound_exact standardBridge,nEnv_game,sEnv_game]

theorem std_game_equiv:
    Holds standardStructure Fin.elim0 NormalizedFlatD↔∃l:Lead,∀c:Challenge,∃r:Reply,Game l c r:=by
  rw [flat_shape]
  change (∃ E D Q0 B0 R:Nat,∀F w:Nat,∃T Q B N Z K a:Nat,
      Holds standardStructure (gameEnv ⟨E,D,Q0,B0,R⟩ ⟨F,w⟩ ⟨T,Q,B,N,Z,K,a⟩) (embedOpen flatAtom))↔_
  constructor
  · rintro ⟨E,D,Q0,B0,R,h⟩
    refine ⟨⟨E,D,Q0,B0,R⟩,?_⟩
    intro c
    obtain ⟨T,Q,B,N,Z,K,a,hr⟩:=h c.F c.w
    exact ⟨⟨T,Q,B,N,Z,K,a⟩,(standard_open _ _).mp hr⟩
  · rintro ⟨l,h⟩
    refine ⟨l.E,l.D,l.Q0,l.B0,l.R,?_⟩
    intro F w
    obtain ⟨r,hr⟩:=h ⟨F,w⟩
    exact ⟨r.T,r.Q,r.B,r.N,r.Z,r.K,r.a,(standard_open _ _).mpr hr⟩

theorem std_ordinary_game:
    Holds standardStructure Fin.elim0 ATG.PaperII.BinarySharpSAT1071.BinaryTDec↔∃l:Lead,∀c:Challenge,∃r:Reply,Game l c r:=
  (normalized_flat_D_equiv std_UOpen).symm.trans std_game_equiv

-- Only the lengths of the seven numeric carrier words enter the matrix.
-- All actual code, rank, trace, clock, and assignment words are unchanged.
theorem game_carrier_congr (l l':Lead)(c:Challenge)(r r':Reply)
    (hE:l.E=l'.E)(hR:l.R=l'.R)
    (hd:l.D.size=l'.D.size)(hq0:l.Q0.size=l'.Q0.size)(hb0:l.B0.size=l'.B0.size)
    (ht:r.T.size=r'.T.size)(hq:r.Q.size=r'.Q.size)(hb:r.B.size=r'.B.size)(hn:r.N.size=r'.N.size)
    (hZ:r.Z=r'.Z)(hK:r.K=r'.K)(ha:r.a=r'.a):
    Game l c r↔Game l' c r':=by
  rw [game_exact,game_exact,hE,hR,hd,hq0,hb0,ht,hq,hb,hn,hZ,hK,ha]

#print axioms flat_shape
#print axioms maps14_simple
#print axioms nEnv_game
#print axioms sEnv_game
#print axioms game_exact
#print axioms std_game_equiv
#print axioms std_ordinary_game
#print axioms game_carrier_congr
end
end G3510
