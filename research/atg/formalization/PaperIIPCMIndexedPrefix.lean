import PaperIISourceBoundedLCC

/-! Exact native list search with an external witness index on the
negative test. The index is only in the proof-level LCC wrapper and is
not an extra field in the actual SAT assignment word or source output.
Positive verification is exactly the original rawV. -/
namespace ATG.PaperII.PCMIndexedPrefix
open PaperI.Native Loader DynamicStages DynamicLCC SourceModel SourceStageAdequacy
open SourceLCC
abbrev B := PaperI.Native.Bits
abbrev Tagged := B×Nat

def tagG (g:Nat→B→B) (i:Nat) (x:B):Tagged:=(g i x,0)
def tagH (h:Nat→B→B) (j:Nat) (x:B):Tagged:=(h j x,j)
def tagV (F a:Tagged):Bool:=rawV F.1 a.1
def tagR (R:Nat→B→B→B→Bool) (x:B) (F c:Tagged):Bool:=R c.2 x F.1 c.1

def IndexedLCC (U:Large B) (g h:Nat→B→B) (R:Nat→B→B→B→Bool):Prop:=
  LCC U (tagG g) (tagH h) tagV (tagR R)

theorem indexed_positive (U:Large B) (g h:Nat→B→B) (i:Nat):
    Positive U (tagG g) (tagH h) tagV i ↔ Positive U g h rawV i := Iff.rfl

def indexedRealizes (g h:Nat→B→B) (R:Nat→B→B→B→Bool)
    (stage:B→(Nat×Nat)→Spec) (i:Nat):Prop :=
  ∀ x p, let s:=stage x p
    s.2.gen.key=g p.1 x ∧
      (s.2.gen.key=g i x → (checkOK s.1.positive s.2.pos ↔ rawV (g i x) (h p.2 x)=true)) ∧
      (s.2.gen.key=g i x→¬checkOK s.1.positive s.2.pos→
        (checkOK s.1.negative s.2.neg ↔ R p.2 x (g i x) (h p.2 x)=true))

theorem indexed_candidate (g h:Nat→B→B) (R:Nat→B→B→B→Bool)
    (stage:B→(Nat×Nat)→Spec) (i:Nat) (hs:indexedRealizes g h R stage i)
    (x:B) (p:Nat×Nat):
    actualCandidate (stage x p) (g i x)=candidate (tagG g) (tagH h) tagV (tagR R) i p x:=by
  have ⟨hg,hp,hn⟩:=hs x p
  unfold actualCandidate candidate
  simp only [tagG,tagH,tagV,tagR,Prod.mk.injEq,and_true]
  by_cases he:g p.1 x=g i x
  · have hkey:(stage x p).2.gen.key=g i x:=hg.trans he
    rw [if_pos he,if_pos hkey]
    by_cases hv:rawV (g i x) (h p.2 x)=true
    · have hh:checkOK (stage x p).1.positive (stage x p).2.pos:=(hp hkey).mpr hv
      simp [hv,hh]
    · have hh:¬checkOK (stage x p).1.positive (stage x p).2.pos:=fun hc=>hv ((hp hkey).mp hc)
      by_cases hr:R p.2 x (g i x) (h p.2 x)=true
      · have hneg:checkOK (stage x p).1.negative (stage x p).2.neg:=(hn hkey hh).mpr hr
        simp [hv,hh,hr,hneg]
      · have hneg:¬checkOK (stage x p).1.negative (stage x p).2.neg:=fun hc=>hr ((hn hkey hh).mp hc)
        simp [hv,hh,hr,hneg]
  · have hnkey:(stage x p).2.gen.key≠g i x:=by rw [hg]; exact he
    simp [he,hnkey]

theorem indexed_prefix (U:Large B) (g h:Nat→B→B) (R:Nat→B→B→B→Bool)
    (stage:B→(Nat×Nat)→Spec) (i:Nat) (hc:IndexedLCC U g h R)
    (hs:indexedRealizes g h R stage i):
    ∃ (a b:Nat) (v:Bool),(v=true↔Positive U g h rawV i) ∧
      ∀ l:List (Nat×Nat),(i,a)∈l→(i,b)∈l→
        U.mem (fun x=>firstVerdict ((l.map (stage x)).map
          (fun s=>actualCandidate s (g i x)))=some v):=by
  obtain ⟨a,b,v,hv,hlist⟩:=lcc_finite_prefix U (tagG g) (tagH h) tagV (tagR R) hc i
  refine ⟨a,b,v,hv,?_⟩
  intro l ha hb
  apply U.mono _ (hlist l ha hb)
  intro x hx
  have he:((l.map (stage x)).map (fun s=>actualCandidate s (g i x)))=
      l.map (fun p=>candidate (tagG g) (tagH h) tagV (tagR R) i p x):=by
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    exact indexed_candidate g h R stage i hs x p
  rw [he]
  exact hx

theorem indexed_source_realizes (g h:Nat→Routine) (R:Pair→NegativeFamily)
    (neg:Nat→B→B→B→Bool) (i:Nat) (T:B→Nat)
    (hn:∀ x p,value (g p.1) x=value (g i) x → rawV (value (g i) x) (value (h p.2) x)≠true→
      (checkOK ((R p).negativeCode x) ((R p).report x (value (g i) x) (T x)) ↔
        neg p.2 x (value (g i) x) (value (h p.2) x)=true)):
    indexedRealizes (fun j x=>value (g j) x) (fun j x=>value (h j) x) neg
      (fun x p=>actualSpec g h R x (value (g i) x) (T x) p) i:=by
  intro x p
  refine ⟨rfl,fun _=>positive_exact _ _ _ _ _ _ _,?_⟩
  intro hk hn'
  exact hn x p hk (fun hp=>hn' ((positive_exact _ _ _ _ _ _ _).mpr hp))

#print axioms indexed_positive
#print axioms indexed_candidate
#print axioms indexed_prefix
#print axioms indexed_source_realizes
end ATG.PaperII.PCMIndexedPrefix
