import BatchController
import PaperIIPCMClocked
import PaperIIFiniteFairIndices
/-! Actual clocked descriptor semantics for finite stages. In contrast
to an offline finite-table compilation, each stage executes both
genuine unary generators at runtime; no successful pack is assumed
until exact parser and checker acceptance. -/
namespace ATG.PaperII.BatchRuntime2443
open BatchModel (Raw Row Pack Checker ValidPack checkPack checkPack_exact val)
open PaperI.Native (mark)
open PCMEnum (Routine routineAt wordCode encodeRoutine routineAt_surjective)
open PCMClocked (searchValue decisionValue)
open FiniteFairIndices (squarePrefix square_mem nested_prefix)

def rowEncode (r:Row):Raw:=ConePack.encode [r.raw,[r.bit],r.witness]
def rowDecode (w:Raw):Option Row:=do
  match ← ConePack.decode w with
  | [F,[b],a]=>some ⟨F,b,a⟩
  | _=>none

theorem rowRoundtrip (r:Row):rowDecode (rowEncode r)=some r:=by
  cases r
  simp [rowDecode,rowEncode,ConePack.decode_complete,Bind.bind,Option.bind]

def packEncode (p:Pack):Raw:=
  ConePack.encode [ConePack.encode (p.rows.map rowEncode),p.receipt]

def parseRows : List Raw→Option (List Row)
  | []=>some []
  | w::ws=>do let r←rowDecode w; let rs←parseRows ws; pure (r::rs)

theorem parseRowsRoundtrip (L:List Row):
    parseRows (L.map rowEncode)=some L:=by
  induction L with
  | nil => rfl
  | cons r rs ih=>simp [parseRows,rowRoundtrip,ih,Bind.bind,Option.bind]

def packDecode (w:Raw):Option Pack:=do
  match ← ConePack.decode w with
  | [body,receipt]=>do
      let ws←ConePack.decode body
      let rows←parseRows ws
      pure ⟨rows,receipt⟩
  | _=>none

theorem packRoundtrip (p:Pack):packDecode (packEncode p)=some p:=by
  cases p
  simp [packEncode,packDecode,ConePack.decode_complete,parseRowsRoundtrip,Bind.bind,Option.bind]

def sourceSeed (m:Nat):Raw:=mark (List.replicate m true)

def generator (i m:Nat):List Raw:=
  (ConePack.decode (searchValue (routineAt i) (sourceSeed m))).getD []

def produced (j m:Nat):Option Pack:=
  packDecode (searchValue (routineAt j) (sourceSeed m))

/-- The safety checker is itself one literal clocked actual decision
descriptor, receiving a framed unary seed and exact formula/receipt. -/
def nativeChecker (r:Routine):Checker:=
  fun m F C=>decisionValue r (ConePack.encode [sourceSeed m,F,C])

theorem generator_source (g:Routine)(m:Nat):
    generator (wordCode (encodeRoutine g)) m =
      (ConePack.decode (searchValue g (sourceSeed m))).getD []:=by
  simp [generator,routineAt_surjective]

theorem producer_source (g:Routine)(m:Nat):
    produced (wordCode (encodeRoutine g)) m =
      packDecode (searchValue g (sourceSeed m)):=by
  simp [produced,routineAt_surjective]

/-- A three-valued result: absence, checked YES row, checked NO row.
No default NO is accepted as a matching pack. -/
def stage (r:Routine)(m:Nat)(F:Raw)(ij:Nat×Nat):Option Row:=
  match produced ij.2 m with
  | none=>none
  | some p=>BatchModel.acceptedMatch (nativeChecker r) m F (generator ij.1 m,p)

theorem stage_sound (r:Routine)(m:Nat)(F:Raw)(ij:Nat×Nat)(row:Row)
    (h:stage r m F ij=some row):
    ∃ p, produced ij.2 m=some p ∧
      ValidPack (nativeChecker r) m (generator ij.1 m) p ∧ row∈p.rows ∧ row.raw=F:=by
  unfold stage at h
  cases hp:produced ij.2 m with
  | none=>simp [hp] at h
  | some p=>
    simp only [hp] at h
    unfold BatchModel.acceptedMatch at h
    split at h
    · rename_i hcheck
      have hc:ValidPack (nativeChecker r) m (generator ij.1 m) p:=
        (checkPack_exact _ _ _ _).mp hcheck
      have hm:=List.mem_of_find?_eq_some h
      have htest:=List.find?_some h
      exact ⟨p,rfl,hc,hm,by simpa using htest⟩
    · contradiction

theorem stage_success (r:Routine)(m:Nat)(F:Raw)(ij:Nat×Nat)(p:Pack)
    (hp:produced ij.2 m=some p)
    (hv:ValidPack (nativeChecker r) m (generator ij.1 m) p)
    (hf:F∈generator ij.1 m):
    ∃ row,stage r m F ij=some row:=by
  obtain ⟨row,hrow⟩:=BatchModel.acceptedMatch_exists (nativeChecker r) m F
    (generator ij.1 m,p) hv hf
  exact ⟨row,by simp [stage,hp,hrow]⟩

/-- Lazy finite-prefix controller. Crucially later higher-degree stages
are not evaluated before an earlier accepted literal match. -/
def runtime (r:Routine)(m:Nat)(F:Raw):List (Nat×Nat)→Option ((Nat×Nat)×Row)
  | []=>none
  | ij::tail=>
    match stage r m F ij with
    | some row=>some (ij,row)
    | none=>runtime r m F tail

theorem runtime_sound (r:Routine)(m:Nat)(F:Raw)(ps:List (Nat×Nat))
    (ij:Nat×Nat)(row:Row)(h:runtime r m F ps=some (ij,row)):
    ij∈ps ∧ stage r m F ij=some row:=by
  induction ps with
  | nil=>simp [runtime] at h
  | cons p ps ih=>
    cases hs:stage r m F p with
    | none=>
      have hh:=ih (by simpa [runtime,hs] using h)
      exact ⟨List.mem_cons_of_mem _ hh.1,hh.2⟩
    | some a=>
      have he:p=ij ∧ a=row:=by simpa [runtime,hs] using h
      exact ⟨by simp [he.1],by simpa [he.1,he.2] using hs⟩

theorem runtime_exists (r:Routine)(m:Nat)(F:Raw)(ps:List (Nat×Nat))
    (ij:Nat×Nat)(row:Row)(hin:ij∈ps)(h:stage r m F ij=some row):
    ∃ result,runtime r m F ps=some result:=by
  induction ps with
  | nil=>simp at hin
  | cons p ps ih=>
    cases hs:stage r m F p with
    | some a=>exact ⟨(p,a),by simp [runtime,hs]⟩
    | none=>
      rcases List.mem_cons.mp hin with he|hh
      · rw [he] at h; rw [h] at hs; contradiction
      · obtain ⟨v,hv⟩:=ih hh
        exact ⟨v,by simp [runtime,hs,hv]⟩

theorem runtime_prefix_stable (r:Routine)(m:Nat)(F:Raw)(ps qs:List (Nat×Nat))
    (v : (Nat×Nat)×Row) (h : runtime r m F ps=some v) :
    runtime r m F (ps++qs)=some v := by
  induction ps with
  | nil=>simp [runtime] at h
  | cons p ps ih=>
    cases hs:stage r m F p with
    | none=>
      have hr:=ih (by simpa [runtime,hs] using h)
      simp [runtime,hs,hr]
    | some a=>simpa [runtime,hs] using h

def fairRuntime (r:Routine)(m:Nat)(F:Raw):Option ((Nat×Nat)×Row):=
  runtime r m F (squarePrefix m)

/-- Any fixed successful generator pair appears in a fixed finite prefix,
then every later schedule agrees with that prefix result. -/
theorem fair_success (r:Routine)(m i j:Nat)(F:Raw)(row:Row)
    (hi:i<m)(hj:j<m)(h:stage r m F (i,j)=some row):
    ∃ result,runtime r m F (squarePrefix (max i j+1))=some result ∧
      fairRuntime r m F=some result:=by
  have hm:(i,j)∈squarePrefix (max i j+1):=(square_mem _ _ _).mpr ⟨by omega,by omega⟩
  obtain ⟨v,hv⟩:=runtime_exists _ _ _ _ _ _ hm h
  obtain ⟨tail,ht⟩:=nested_prefix (max i j+1) m (by omega)
  exact ⟨v,hv,by rw [fairRuntime,ht];exact runtime_prefix_stable _ _ _ _ _ _ hv⟩

#print axioms rowRoundtrip
#print axioms packRoundtrip
#print axioms generator_source
#print axioms producer_source
#print axioms stage_sound
#print axioms stage_success
#print axioms runtime_sound
#print axioms runtime_exists
#print axioms runtime_prefix_stable
#print axioms fair_success
end ATG.PaperII.BatchRuntime2443
