import NativeERSound2537
namespace A3294
open NativeERSound2537
set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-- Actual source raw clauses (x or y) and (!x or y), then literal DAG seed
    generated in source_lift.py using only native ER records. -/
def dagSource : List Clause := [[(1,true),(2,true)],[(1,false),(2,true)]]
def dagRows : List Record := [
  .extension 3 (1,true) (1,false),
  .resolution 2 3 (1,true) [(3,false)],
  .extension 4 (3,true) (3,true),
  .extension 5 (4,true) (3,false),
  .extension 6 (4,false) (3,true),
  .extension 7 (5,false) (6,false),
  .extension 8 (7,false) (3,true),
  .extension 9 (7,true) (3,false),
  .extension 10 (8,false) (9,false),
  .extension 11 (1,true) (1,true),
  .extension 12 (11,true) (1,false),
  .extension 13 (11,false) (1,true),
  .extension 14 (12,false) (13,false),
  .extension 15 (10,false) (14,false),
  .extension 16 (15,true) (3,false),
  .extension 17 (2,true) (2,true),
  .extension 18 (17,true) (2,false),
  .extension 19 (17,false) (2,true),
  .extension 20 (18,false) (19,false),
  .extension 21 (10,false) (20,false),
  .extension 22 (21,true) (3,false),
  .extension 23 (3,false) (3,false),
  .extension 24 (23,true) (3,true),
  .extension 25 (23,false) (3,false),
  .extension 26 (24,false) (25,false),
  .extension 27 (10,false) (26,false),
  .extension 28 (27,true) (3,false),
  .extension 29 (3,false) (1,false),
  .extension 30 (3,true) (1,true),
  .extension 31 (29,false) (30,false),
  .extension 32 (3,false) (31,false),
  .extension 33 (3,false) (2,false),
  .extension 34 (3,true) (2,true),
  .extension 35 (33,false) (34,false),
  .extension 36 (32,true) (35,false),
  .extension 37 (3,false) (36,false),
  .extension 38 (3,true) (36,true),
  .extension 39 (37,false) (38,false),
  .extension 40 (3,false) (39,false),
  .extension 41 (3,false) (1,true),
  .extension 42 (41,true) (35,false),
  .extension 43 (3,false) (42,false),
  .extension 44 (3,true) (42,true),
  .extension 45 (43,false) (44,false),
  .extension 46 (40,true) (45,false),
  .extension 47 (3,false) (46,false),
  .extension 48 (3,true) (46,true),
  .extension 49 (47,false) (48,false),
  .extension 50 (10,false) (49,false),
  .extension 51 (50,true) (3,false),
  .resolution 38 34 (13,true) [(1,true),(12,true),(14,true)],
  .resolution 150 30 (12,true) [(1,true),(11,true),(14,true)],
  .resolution 151 27 (11,true) [(1,true),(14,true)],
  .resolution 38 33 (13,true) [(11,false),(12,true),(14,true)],
  .resolution 153 31 (12,true) [(11,false),(1,false),(14,true)],
  .resolution 154 29 (11,false) [(1,false),(14,true)],
  .resolution 152 155 (1,true) [(14,true)],
  .resolution 156 40 (14,true) [(15,false)],
  .resolution 157 42 (15,false) [(16,false)],
  .resolution 56 52 (19,true) [(2,true),(18,true),(20,true)],
  .resolution 159 48 (18,true) [(2,true),(17,true),(20,true)],
  .resolution 160 45 (17,true) [(2,true),(20,true)],
  .resolution 56 51 (19,true) [(17,false),(18,true),(20,true)],
  .resolution 162 49 (18,true) [(17,false),(2,false),(20,true)],
  .resolution 163 47 (17,false) [(2,false),(20,true)],
  .resolution 161 164 (2,true) [(20,true)],
  .resolution 165 58 (20,true) [(21,false)],
  .resolution 166 60 (21,false) [(22,false)],
  .resolution 74 69 (25,true) [(23,false),(24,true),(26,true)],
  .resolution 168 67 (24,true) [(23,false),(3,true),(26,true)],
  .resolution 169 65 (23,false) [(3,true),(26,true)],
  .weakening 5 [(3,false),(26,true)],
  .resolution 170 171 (3,true) [(26,true)],
  .resolution 172 76 (26,true) [(27,false)],
  .resolution 173 78 (27,false) [(28,false)],
  .resolution 107 102 (36,true) [(3,true),(32,true),(37,true)],
  .resolution 175 91 (32,true) [(31,false),(3,true),(37,true)],
  .resolution 176 89 (31,false) [(3,true),(29,true),(30,true),(37,true)],
  .resolution 177 84 (30,true) [(3,true),(29,true),(37,true)],
  .resolution 178 5 (3,true) [(29,true),(37,true)],
  .resolution 179 111 (37,true) [(39,false),(29,true)],
  .resolution 180 82 (29,true) [(39,false),(1,false)],
  .resolution 0 181 (1,true) [(39,false),(2,true)],
  .resolution 107 103 (36,true) [(35,false),(3,true),(37,true)],
  .resolution 183 101 (35,false) [(3,true),(33,true),(34,true),(37,true)],
  .resolution 184 96 (34,true) [(3,true),(33,true),(37,true)],
  .resolution 185 5 (3,true) [(33,true),(37,true)],
  .resolution 186 111 (37,true) [(39,false),(33,true)],
  .resolution 187 94 (33,true) [(39,false),(2,false)],
  .resolution 182 188 (2,true) [(39,false)],
  .resolution 5 116 (3,false) [(39,true),(40,true)],
  .resolution 190 189 (39,true) [(40,true)],
  .resolution 5 125 (3,false) [(42,true),(43,true)],
  .resolution 192 129 (43,true) [(45,false),(42,true)],
  .resolution 193 120 (42,true) [(45,false),(41,true)],
  .resolution 194 118 (41,true) [(45,false),(1,true)],
  .resolution 1 195 (1,false) [(45,false),(2,true)],
  .resolution 125 121 (42,true) [(35,false),(3,true),(43,true)],
  .resolution 197 101 (35,false) [(3,true),(33,true),(34,true),(43,true)],
  .resolution 198 96 (34,true) [(3,true),(33,true),(43,true)],
  .resolution 199 5 (3,true) [(33,true),(43,true)],
  .resolution 200 129 (43,true) [(45,false),(33,true)],
  .resolution 201 94 (33,true) [(45,false),(2,false)],
  .resolution 196 202 (2,true) [(45,false)],
  .resolution 191 134 (40,true) [(45,true),(46,true)],
  .resolution 204 203 (45,true) [(46,true)],
  .resolution 5 138 (3,false) [(48,false)],
  .resolution 206 143 (48,false) [(47,true),(49,true)],
  .resolution 207 136 (47,true) [(46,false),(49,true)],
  .resolution 208 205 (46,false) [(49,true)],
  .resolution 209 145 (49,true) [(50,false)],
  .resolution 210 147 (50,false) [(51,false)]
]
def guardRows : List (Nat × Clause) :=
  [(5,[(3,false)]),(5,[(3,false)]),(158,[(16,false)]),(167,[(22,false)]),(174,[(28,false)]),(211,[(51,false)])]

theorem all_guard_units :
    ((run (2,dagSource) dagRows).map (fun s =>
      guardRows.all (fun p => s.2[p.1]? == some p.2)))=some true := by decide

theorem final_guard_unit :
    ((run (2,dagSource) dagRows).map (fun s => s.2[211]?))=some (some [(51,false)]) := by decide

theorem native_dag_width :
    ((run (2,dagSource) dagRows).map Prod.fst)=some 51 := by decide

#print axioms all_guard_units
#print axioms final_guard_unit
#print axioms native_dag_width
end A3294
