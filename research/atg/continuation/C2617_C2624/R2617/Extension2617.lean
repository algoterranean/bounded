import Inference2617
import WireLit2601
namespace ATG.PAResearch.R2617
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2577 ATG.PAResearch.R2585
open ATG.PAResearch.R2601 ATG.PAResearch.R2609 EFNative2545
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

-- Actual lnode: find variable node; for a negative literal additionally
-- lookup NOT of that exact variable node using the normalized original key.
def LiteralLookup (G:ArenaTables A)(K i n s:A.α):Prop :=
  ∃j,KeyLookup A P G K j (numA A 2) A.zero A.zero n∧
    ((s=oneA A∧i=j)∨(s=A.zero∧KeyLookup A P G K i (numA A 3) (A.succ j) A.zero A.zero))

theorem literalLookup_match (G:ArenaTables A)(K i n s:A.α)
    (h:LiteralLookup A P G K i n s):SignedMatch A P G K i n s:=by
  obtain ⟨j,hj,hpos|hneg⟩:=h
  · obtain ⟨hs,rfl⟩:=hpos
    exact Or.inl ⟨hs,hj.1,hj.2.1,hj.2.2.2.2⟩
  · obtain ⟨hs,hi⟩:=hneg
    exact Or.inr ⟨hs,j,⟨hj.1,hj.2.1,hj.2.2.2.2⟩,hi.1,hi.2.1,hi.2.2.1⟩

theorem literalLookup_unique (G:ArenaTables A)(K i j n s:A.α)
    (hd:NoDuplicate A P G K)(h:LiteralLookup A P G K i n s)(h':LiteralLookup A P G K j n s):i=j:=by
  obtain ⟨v,hv,hi⟩:=h
  obtain ⟨w,hw,hj⟩:=h'
  have hE:=keyLookup_unique A P G K v w _ _ _ _ hd hv hw
  subst w
  rcases hi with ⟨hi,rfl⟩|⟨hi,hk⟩ <;> rcases hj with ⟨hj,rfl⟩|⟨hj,hk'⟩
  · rfl
  · exact False.elim ((C0).noZero A.zero (hi.symm.trans hj))
  · exact False.elim ((C0).noZero A.zero (hj.symm.trans hi))
  · exact keyLookup_unique A P G K i j _ _ _ _ hd hk hk'

def literalAtD (K i n s:PATerm)(g:Nat→PATerm):DFormula :=
  .ex (dand (keyLookupD (liftT K) (.var 0) (numT 2) .zero .zero (liftT n) (fun j=>liftT (g j)))
    (dor (dand (.eq (liftT s) (.succ .zero)) (.eq (liftT i) (.var 0)))
      (dand (.eq (liftT s) .zero)
        (keyLookupD (liftT K) (liftT i) (numT 3) (.succ (.var 0)) .zero .zero
          (fun j=>liftT (g j))))))

theorem literalAtD_eval (ρ:A.Env)(G:ArenaTables A)(K i n s:PATerm)(g:Nat→PATerm)
    (hg:∀j,teval E ρ (g j)=tableEnv A G j):
    feval E ρ (literalAtD K i n s g)↔LiteralLookup A P G
      (teval E ρ K) (teval E ρ i) (teval E ρ n) (teval E ρ s):=by
  unfold literalAtD LiteralLookup
  change (∃j,feval E (push j ρ) (dand _ _))↔_
  have hT(j:A.α):TableTerms A P (push j ρ) G (fun k=>liftT (g k)):=by
    exact ⟨(Arithmetic.liftT_eval E j ρ (g 0)).trans (hg 0),
      (Arithmetic.liftT_eval E j ρ (g 1)).trans (hg 1),
      (Arithmetic.liftT_eval E j ρ (g 2)).trans (hg 2),
      (Arithmetic.liftT_eval E j ρ (g 3)).trans (hg 3),
      (Arithmetic.liftT_eval E j ρ (g 4)).trans (hg 4),
      (Arithmetic.liftT_eval E j ρ (g 5)).trans (hg 5),
      (Arithmetic.liftT_eval E j ρ (g 6)).trans (hg 6),
      (Arithmetic.liftT_eval E j ρ (g 7)).trans (hg 7)⟩
  have hV(j:A.α):feval E (push j ρ) (keyLookupD (liftT K) (.var 0) (numT 2) .zero .zero (liftT n) (fun k=>liftT (g k)))↔
    KeyLookup A P G (teval E ρ K) j (numA A 2) A.zero A.zero (teval E ρ n):=by
    have hh:=keyLookupD_eval A P (push j ρ) G (fun k=>liftT (g k)) (liftT K) (.var 0) (numT 2) .zero .zero (liftT n) (hT j)
    have hK:=Arithmetic.liftT_eval E j ρ K
    have hn:=Arithmetic.liftT_eval E j ρ n
    have he:=congrArg₂ (fun k v=>KeyLookup A P G k j (numA A 2) A.zero A.zero v) hK hn
    rw [numT_eval A P] at hh
    exact hh.trans (Iff.of_eq he)
  have hN(j:A.α):feval E (push j ρ) (keyLookupD (liftT K) (liftT i) (numT 3) (.succ (.var 0)) .zero .zero (fun k=>liftT (g k)))↔
    KeyLookup A P G (teval E ρ K) (teval E ρ i) (numA A 3) (A.succ j) A.zero A.zero:=by
    have hh:=keyLookupD_eval A P (push j ρ) G (fun k=>liftT (g k)) (liftT K) (liftT i) (numT 3) (.succ (.var 0)) .zero .zero (hT j)
    have hK:=Arithmetic.liftT_eval E j ρ K
    have hi:=Arithmetic.liftT_eval E j ρ i
    have he:=congrArg₂ (fun k v=>KeyLookup A P G k v (numA A 3) (A.succ j) A.zero A.zero) hK hi
    rw [numT_eval A P] at hh
    exact hh.trans (Iff.of_eq he)
  simp only [Arithmetic.dand_eval,Arithmetic.dor_eval,hV,hN,Arithmetic.feval,Arithmetic.liftT_eval]
  rfl

-- Actual original extension row: [out,100,0,z], readLit(a),readLit(b),
-- z fresh at n+1, both input names old, exact zf/af/bf/gate/iff keys,
-- output maxvar after fresh name and paid cumulative formula size.
def ExtensionRecord (G:ArenaTables A)(K w b u e out n cap total next szA szC mvA mvC z x y sx sy:A.α):Prop :=
  ∃p q zf af bf gate,
    ReadVals A P w b u [out,numA A 100,A.zero,z] p∧
    LitField A P w b p x sx q∧LitField A P w b q y sy e∧
    z=A.succ n∧leP A x n∧leP A y n∧
    KeyLookup A P G K zf (numA A 2) A.zero A.zero z∧
    LiteralLookup A P G K af x sx∧LiteralLookup A P G K bf y sy∧
    KeyLookup A P G K gate (numA A 5) (A.succ af) (A.succ bf) A.zero∧
    KeyLookup A P G K out (numA A 7) (A.succ zf) (A.succ gate) A.zero∧
    BoundedNode A P K mvA mvC z out∧SizeUpdate A P szA szC out total next cap

theorem extensionRecord_match (G:ArenaTables A)(K w b u e out n cap total next szA szC mvA mvC z x y sx sy:A.α)
    (h:ExtensionRecord A P G K w b u e out n cap total next szA szC mvA mvC z x y sx sy):
    ∃zf af bf,PatMatch A P G K (extEnv A zf af bf) extPat out ∧
      VarMatch A P G K zf z∧SignedMatch A P G K af x sx∧SignedMatch A P G K bf y sy:=by
  obtain ⟨p,q,zf,af,bf,gate,_,_,_,_,_,_,hz,ha,hb,hg,ho,_,_⟩:=h
  refine ⟨zf,af,bf,?_,⟨hz.1,hz.2.1,hz.2.2.2.2⟩,
    literalLookup_match A P G K af x sx ha,literalLookup_match A P G K bf y sy hb⟩
  change PatMatch A P G K (extEnv A zf af bf) (.iff (.slot 0) (.conj (.slot 1) (.slot 2))) out
  exact PatMatch.iff ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 (PatMatch.slot 0)
    (PatMatch.conj hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 (PatMatch.slot 1) (PatMatch.slot 2))

-- Actual stage supplies parsed extension variables and signs to the
-- prior separate gate schedule. This theorem is exactly the interface
-- from the literal physical record to NativeExtensionRow.
theorem extensionRecord_source (G:ArenaTables A)(T:GateTables A)
    (K w b u e out n cap total next szA szC mvA mvC z x y sx sy base count la lc lineN k:A.α)
    (h:ExtensionRecord A P G K w b u e out n cap total next szA szC mvA mvC z x y sx sy)
    (hk:ltP A k count)(hz:z=A.succ (A.add base k))
    (hl:x=idxL A P T k)(hr:y=idxR A P T k)
    (hsl:sx=signL A P T k)(hsr:sy=signR A P T k)
    (ho:lineAt A P la lc lineN=out):
    NativeExtensionRow A P G T K base count la lc lineN:=by
  obtain ⟨zf,af,bf,hm,hzf,haf,hbf⟩:=extensionRecord_match A P G K w b u e out n cap total next szA szC mvA mvC z x y sx sy h
  refine ⟨k,zf,af,bf,hk,?_,?_,?_,?_⟩
  · rwa [ho]
  · rwa [←hz]
  · rwa [←hl,←hsl]
  · rwa [←hr,←hsr]

#print axioms literalLookup_match
#print axioms literalLookup_unique
#print axioms literalAtD_eval
#print axioms extensionRecord_match
#print axioms extensionRecord_source

def litArgs (w b u n s r:PATerm):TS
  | 0=>w | 1=>b | 2=>u | 3=>n | 4=>s | _=>r
def litAt (w b u n s r:PATerm):DFormula:=substF (litArgs w b u n s r) litFieldD
theorem litAt_eval (ρ:A.Env)(w b u n s r:PATerm):
    feval E ρ (litAt w b u n s r)↔LitField A P (teval E ρ w) (teval E ρ b)
      (teval E ρ u) (teval E ρ n) (teval E ρ s) (teval E ρ r):=by
  unfold litAt
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT E ρ (litArgs w b u n s r)=litEnv A (teval E ρ w) (teval E ρ b)
      (teval E ρ u) (teval E ρ n) (teval E ρ s) (teval E ρ r):=by
    funext i;rcases i with _|_|_|_|_|i <;> rfl
  rw [hm,litFieldD_eval A P]

-- w,b,u,end,out,n,cap,total,next,K,szA,szC,mvA,mvC,z,x,y,sx,sy,G fields.
-- Bound p,q,zf,af,bf,gate in that order; last binder slot 0.
def extTableTerms (j:Nat):PATerm:=.var (j+25)

def extensionBodyD : DFormula :=
  dand (readValsD (.var 6) (.var 7) (.var 8) (.var 5) [.var 10,numT 100,.zero,.var 20])
  (dand (litAt (.var 6) (.var 7) (.var 5) (.var 21) (.var 23) (.var 4))
    (dand (litAt (.var 6) (.var 7) (.var 4) (.var 22) (.var 24) (.var 9))
      (dand (.eq (.var 20) (.succ (.var 11)))
        (dand (dle (.var 21) (.var 11))
          (dand (dle (.var 22) (.var 11))
            (dand (keyLookupD (.var 15) (.var 3) (numT 2) .zero .zero (.var 20) extTableTerms)
              (dand (literalAtD (.var 15) (.var 2) (.var 21) (.var 23) extTableTerms)
                (dand (literalAtD (.var 15) (.var 1) (.var 22) (.var 24) extTableTerms)
                  (dand (keyLookupD (.var 15) (.var 0) (numT 5) (.succ (.var 2)) (.succ (.var 1)) .zero extTableTerms)
                    (dand (keyLookupD (.var 15) (.var 10) (numT 7) (.succ (.var 3)) (.succ (.var 0)) .zero extTableTerms)
                      (dand (boundNodeD (.var 15) (.var 18) (.var 19) (.var 20) (.var 10))
                        (sizeUpdateD (.var 16) (.var 17) (.var 10) (.var 13) (.var 14) (.var 12)))))))))))))

def extensionD : DFormula:=.ex (.ex (.ex (.ex (.ex (.ex extensionBodyD)))))

def extensionEnv (G:ArenaTables A)(K w b u e out n cap total next szA szC mvA mvC z x y sx sy:A.α):A.Env
  | 0=>w | 1=>b | 2=>u | 3=>e | 4=>out | 5=>n | 6=>cap | 7=>total | 8=>next
  | 9=>K | 10=>szA | 11=>szC | 12=>mvA | 13=>mvC | 14=>z | 15=>x | 16=>y
  | 17=>sx | 18=>sy | j+19=>tableEnv A G j

theorem extensionD_eval (G:ArenaTables A)(K w b u e out n cap total next szA szC mvA mvC z x y sx sy:A.α):
    feval E (extensionEnv A G K w b u e out n cap total next szA szC mvA mvC z x y sx sy) extensionD↔
      ExtensionRecord A P G K w b u e out n cap total next szA szC mvA mvC z x y sx sy:=by
  let ρ:=extensionEnv A G K w b u e out n cap total next szA szC mvA mvC z x y sx sy
  unfold extensionD ExtensionRecord
  change (∃p q zf af bf gate,feval E (push gate (push bf (push af (push zf (push q (push p ρ)))))) extensionBodyD)↔_
  have hg(p q zf af bf gate:A.α):∀j,teval E (push gate (push bf (push af (push zf (push q (push p ρ)))))) (extTableTerms j)=tableEnv A G j:=by
    intro j;rfl
  have ht(p q zf af bf gate:A.α):TableTerms A P (push gate (push bf (push af (push zf (push q (push p ρ)))))) G extTableTerms:=
    ⟨hg _ _ _ _ _ _ 0,hg _ _ _ _ _ _ 1,hg _ _ _ _ _ _ 2,hg _ _ _ _ _ _ 3,
     hg _ _ _ _ _ _ 4,hg _ _ _ _ _ _ 5,hg _ _ _ _ _ _ 6,hg _ _ _ _ _ _ 7⟩
  simp only [extensionBodyD,Arithmetic.dand_eval,readValsD_eval A P,litAt_eval A P,
    Arithmetic.dle_eval E H,
    literalAtD_eval A P _ G _ _ _ _ _ (hg _ _ _ _ _ _),
    boundNodeD_eval A P,sizeUpdateD_eval A P,List.map_cons,List.map_nil,numT_eval A P]
  constructor
  · rintro ⟨p,q,zf,af,bf,gate,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
    let ρ':=push gate (push bf (push af (push zf (push q (push p ρ)))))
    have hk1:=keyLookupD_eval A P ρ' G extTableTerms (.var 15) (.var 3) (numT 2) .zero .zero (.var 20) (ht p q zf af bf gate)
    have hk2:=keyLookupD_eval A P ρ' G extTableTerms (.var 15) (.var 0) (numT 5) (.succ (.var 2)) (.succ (.var 1)) .zero (ht p q zf af bf gate)
    have hk3:=keyLookupD_eval A P ρ' G extTableTerms (.var 15) (.var 10) (numT 7) (.succ (.var 3)) (.succ (.var 0)) .zero (ht p q zf af bf gate)
    rw [numT_eval A P] at hk1 hk2 hk3
    exact ⟨p,q,zf,af,bf,gate,h1,h2,h3,h4,h5,h6,hk1.mp h7,h8,h9,hk2.mp h10,hk3.mp h11,h12,h13⟩
  · rintro ⟨p,q,zf,af,bf,gate,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
    let ρ':=push gate (push bf (push af (push zf (push q (push p ρ)))))
    have hk1:=keyLookupD_eval A P ρ' G extTableTerms (.var 15) (.var 3) (numT 2) .zero .zero (.var 20) (ht p q zf af bf gate)
    have hk2:=keyLookupD_eval A P ρ' G extTableTerms (.var 15) (.var 0) (numT 5) (.succ (.var 2)) (.succ (.var 1)) .zero (ht p q zf af bf gate)
    have hk3:=keyLookupD_eval A P ρ' G extTableTerms (.var 15) (.var 10) (numT 7) (.succ (.var 3)) (.succ (.var 0)) .zero (ht p q zf af bf gate)
    rw [numT_eval A P] at hk1 hk2 hk3
    exact ⟨p,q,zf,af,bf,gate,h1,h2,h3,h4,h5,h6,hk1.mpr h7,h8,h9,hk2.mpr h10,hk3.mpr h11,h12,h13⟩

#print axioms litAt_eval
#print axioms extensionD_eval
end ATG.PAResearch.R2617
