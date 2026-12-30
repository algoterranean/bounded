import IndexedGuard
namespace ATG.PaperII.RawGuard2694
open PCMClocked PCMEnum PCMNativeCert ConePack IndexedGuard2686

def encodeCert (c : Cert) : Word := encode [c.time,c.degree,c.trace,encode c.clock]
def decodeCert (w : Word) : Option Cert := do
  match ← decode w with
  | [t,d,r,c] =>
    let clock ← decode c
    pure ⟨t,d,r,clock⟩
  | _ => none

theorem decodeCert_complete (c : Cert) : decodeCert (encodeCert c)=some c := by
  cases c
  simp [decodeCert,encodeCert,decode_complete,Bind.bind,Option.bind]

def rawPairCheck (h d : Routine) (x : Word) (D : Word→Word) (good : Word→Bool) (w : Word) : Bool :=
  (do
    let [hc,dc] ← decode w | none
    let hcert ← decodeCert hc
    let dcert ← decodeCert dc
    let y ← searchCert h x hcert
    let o ← searchCert d (D y) dcert
    pure (!good o)).getD false

theorem raw_pair_sound (h d : Routine) (x : Word) (D : Word→Word) (good : Word→Bool) (w : Word)
    (hh : rawPairCheck h d x D good w=true) : good (searchValue d (D (searchValue h x)))=false := by
  unfold rawPairCheck at hh
  cases he:decode w with
  | none=>simp [he,Bind.bind,Option.bind] at hh
  | some xs=>
    cases xs with
    | nil=>simp [he,Bind.bind,Option.bind] at hh
    | cons a rest=>
      cases rest with
      | nil=>simp [he,Bind.bind,Option.bind] at hh
      | cons b rest=>
        cases rest with
        | cons c cs=>simp [he,Bind.bind,Option.bind] at hh
        | nil=>
          cases ha:decodeCert a with
          | none=>simp [he,ha,Bind.bind,Option.bind] at hh
          | some hc=>
            cases hb:decodeCert b with
            | none=>simp [he,ha,hb,Bind.bind,Option.bind] at hh
            | some dc=>
              cases h1:searchCert h x hc with
              | none=>simp [he,ha,hb,h1,Bind.bind,Option.bind] at hh
              | some y=>
                cases h2:searchCert d (D y) dc with
                | none=>simp [he,ha,hb,h1,h2,Bind.bind,Option.bind] at hh
                | some o=>
                  rw [searchCert_sound h1,searchCert_sound h2]
                  simpa [he,ha,hb,h1,h2,Bind.bind,Option.bind] using hh

def rawMenu (h d : Routine) (D : Word→Word) (good : Word→Bool) : List Word→List Word→Bool
  | [],[]=>true
  | x::xs,w::ws=>rawPairCheck h d x D good w && rawMenu h d D good xs ws
  | _,_=>false

theorem raw_menu_sound (h d : Routine) (D : Word→Word) (good : Word→Bool)
    (xs ws : List Word) (hr:rawMenu h d D good xs ws=true) :
    ∀ x∈xs,good (searchValue d (D (searchValue h x)))=false := by
  induction xs generalizing ws with
  | nil=>simp
  | cons a xs ih=>cases ws with
    | nil=>simp [rawMenu] at hr
    | cons b ws=>
      simp only [rawMenu,Bool.and_eq_true] at hr
      intro x hx
      rcases List.mem_cons.mp hx with he|hm
      · subst x;exact raw_pair_sound _ _ _ _ _ _ hr.1
      · exact ih _ hr.2 x hm

/-- Entire prefix is checked as exact raw ConePack input; the complete
canonical recipe menu is an ordinary deterministic function of j,m. -/
def rawPrefix (atRecipe : Nat→Routine) (i : Nat) (d : Routine) (D : Word→Word)
    (good : Word→Bool) (inputs : Nat→List Word) (packet : Word) : Bool :=
  match decode packet with
  | none=>false
  | some stages=> (stages.length==i+1) && (List.range stages.length).all (fun j=>
      match decode (stages[j]?.getD []) with
      | none=>false
      | some rows=>rawMenu (atRecipe j) d D good (inputs j) rows)

theorem raw_prefix_covers (atRecipe : Nat→Routine) (i : Nat) (d : Routine) (D : Word→Word)
    (good : Word→Bool) (inputs : Nat→List Word) (packet : Word)
    (hp:rawPrefix atRecipe i d D good inputs packet=true) (j : Nat) (hj:j≤i) :
    ∀ x∈inputs j,good (searchValue d (D (searchValue (atRecipe j) x)))=false := by
  unfold rawPrefix at hp
  cases h:decode packet with
  | none=>simp [h] at hp
  | some stages=>
    simp only [h,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hp
    have hrow := hp.2 j (List.mem_range.mpr (by omega))
    cases hdec:decode (stages[j]?.getD []) with
    | none=>simp [hdec] at hrow
    | some rows=>simp only [hdec] at hrow
                 exact raw_menu_sound _ _ _ _ _ _ hrow

structure Recipe where
  routine : Routine
  exponentWords : List Word

def encodeRecipe (r : Recipe) : Word := encode [encodeRoutine r.routine,encode r.exponentWords]
def decodeRecipe (w : Word) : Option Recipe := do
  let [r,es] ← decode w | none
  let routine ← decodeRoutine r
  let words ← decode es
  pure ⟨routine,words⟩
def recipeAt (j : Nat) : Recipe := (decodeRecipe (wordAt j)).getD ⟨defaultRoutine,[]⟩

theorem recipe_decode (r : Recipe) : decodeRecipe (encodeRecipe r)=some r := by
  cases r
  simp [encodeRecipe,decodeRecipe,decode_complete,decodeRoutine_complete,Bind.bind,Option.bind]

theorem recipe_surj (r : Recipe) : recipeAt (wordCode (encodeRecipe r))=r := by
  simp [recipeAt,wordAt_complete,recipe_decode]

#print axioms decodeCert_complete
#print axioms raw_pair_sound
#print axioms raw_menu_sound
#print axioms raw_prefix_covers
#print axioms recipe_decode
#print axioms recipe_surj
end ATG.PaperII.RawGuard2694
