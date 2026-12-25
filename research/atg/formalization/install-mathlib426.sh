#!/usr/bin/env bash
# Separate official Mathlib source checkout, independent of the PNP Lake project.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
base=${1:-$root/.local/mathlib/mathlib4}
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
export MATHLIB_CACHE_DIR="$root/.local/mathlib/cache"
lean --version
if [[ ! -d "$base/.git" ]]; then
  mkdir -p "$(dirname -- "$base")"
  git clone --depth 1 --branch v4.26.0 https://github.com/leanprover-community/mathlib4.git "$base"
fi
cd "$base"
test "$(git rev-parse HEAD)" = 2df2f0150c275ad53cb3c90f7c98ec15a56a1a67
test "$(cat lean-toolchain)" = leanprover/lean4:v4.26.0
lake exe cache get Mathlib/ModelTheory/Ultraproducts.lean Mathlib/ModelTheory/Satisfiability.lean \
    Mathlib/Data/Nat/ModEq.lean Mathlib/Algebra/Field/Basic.lean \
    Mathlib/Tactic/Ring.lean Mathlib/Tactic/FieldSimp.lean \
    Mathlib/Data/Fintype/Fin.lean Mathlib/Data/Fintype/Pi.lean Mathlib/Data/Finset/Max.lean Mathlib/Algebra/Order/Ring/Int.lean \
    Mathlib/Tactic/DeriveEncodable.lean Mathlib/Data/Set/Countable.lean Mathlib/Data/Finset/Card.lean Mathlib/Data/Nat/Find.lean \
    Mathlib/NumberTheory/Multiplicity.lean Mathlib/FieldTheory/Finite/Basic.lean \
    Mathlib/RingTheory/Polynomial/UniqueFactorization.lean Mathlib/Algebra/MvPolynomial/Degrees.lean Mathlib/Tactic/NormNum.lean Mathlib/LinearAlgebra/Dimension/Constructions.lean Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean \
    Mathlib/LinearAlgebra/LinearIndependent/Basic.lean Mathlib/Algebra/BigOperators/Group/Finset/Powerset.lean \
    Mathlib/Data/Nat/Choose/Central.lean Mathlib/Data/Nat/Choose/Sum.lean Mathlib/Order/Interval/Finset/Nat.lean \
    Mathlib/Algebra/CharP/Algebra.lean Mathlib/Algebra/Ring/GeomSum.lean Mathlib/Data/Fintype/Sum.lean Mathlib/Data/Nat/Log.lean Mathlib/Algebra/BigOperators/Fin.lean \
    Mathlib/Combinatorics/Enumerative/DyckWord.lean Mathlib/Data/List/Sort.lean Mathlib/Data/List/Forall2.lean \
    Mathlib/Data/Nat/Prime/Basic.lean Mathlib/Data/Nat/Sqrt.lean Mathlib/Data/Nat/Bitwise.lean \
    Mathlib/ModelTheory/Complexity.lean Mathlib/Computability/PartrecCode.lean Mathlib/Computability/TuringDegree.lean \
    Mathlib/Data/Real/Archimedean.lean Mathlib/Analysis/Real/Cardinality.lean
lake env lean "$here/MathlibModelTheorySmoke.lean"
