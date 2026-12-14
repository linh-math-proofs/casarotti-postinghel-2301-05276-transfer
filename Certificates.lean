module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace CasarottiPostinghel

/-- The 5 explicit integer witness vectors `G₁, …, G₅ ∈ ℤ⁶` representing invertible
symmetric `3 × 3` matrices. -/
def witnessPtsInt : Array (Array ℤ) :=
#[
  #[1, 0, 0, 1, 0, 1],
  #[1, 1, 0, 2, 1, 3],
  #[2, -1, 1, 1, 2, -1],
  #[0, 1, 2, -1, 1, 2],
  #[3, 1, -2, 2, -1, 1]
]

/-- The 56 nondecreasing triples `(a, b, c)` in `{0, …, 5}` indexing degree-`3` monomials
in `ℂ[u₀, …, u₅]₃`. -/
def mon3Triples : Array (Fin 6 × Fin 6 × Fin 6) :=
  #[(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 3, 3), (0, 3, 4), (0, 3, 5), (0, 4, 4), (0, 4, 5), (0, 5, 5), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 3, 3), (1, 3, 4), (1, 3, 5), (1, 4, 4), (1, 4, 5), (1, 5, 5), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 2, 5), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 4, 4), (2, 4, 5), (2, 5, 5), (3, 3, 3), (3, 3, 4), (3, 3, 5), (3, 4, 4), (3, 4, 5), (3, 5, 5), (4, 4, 4), (4, 4, 5), (4, 5, 5), (5, 5, 5)]

/-- The 28 triples `(a, b, c)` with `a + b + c = 6` indexing degree-`6` monomials
in `ℂ[x₀, x₁, x₂]₆`. -/
def mon6Exps : Array (ℕ × ℕ × ℕ) :=
  #[(0, 0, 6), (0, 1, 5), (0, 2, 4), (0, 3, 3), (0, 4, 2), (0, 5, 1), (0, 6, 0), (1, 0, 5), (1, 1, 4), (1, 2, 3), (1, 3, 2), (1, 4, 1), (1, 5, 0), (2, 0, 4), (2, 1, 3), (2, 2, 2), (2, 3, 1), (2, 4, 0), (3, 0, 3), (3, 1, 2), (3, 2, 1), (3, 3, 0), (4, 0, 2), (4, 1, 1), (4, 2, 0), (5, 0, 1), (5, 1, 0), (6, 0, 0)]

/-- For each of the 28 degree-`6` ternary monomials, a degree-`3` monomial index `k : Fin 56`
mapping to it under the Veronese pullback `u_r ↦ x_i x_j`. -/
def mon6Preimage : Array (Fin 56) :=
  #[55, 54, 51, 50, 48, 47, 46, 45, 35, 34, 32, 31, 30, 20, 19, 17, 16, 15, 14, 10, 9, 8, 5, 4, 3, 2, 1, 0]

/-- The 30 pivot column indices in `Fin 56` for the `30 × 56` partial-derivative matrix. -/
def pivCols30 : Array (Fin 56) :=
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 32, 36]

/-- Explicit `30 × 30` integer submatrix of partial derivatives of the 30 pivot cubics
at `witnessPtsInt`. -/
def matA1 : Array (Array ℤ) :=
#[
  #[3, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3, 2, 0, 4, 2, 6, 1, 0, 2, 1, 3, 0, 0, 0, 0, 4, 2, 6, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 2, 0, 2, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 2, 6, 0, 0, 0, 4, 6, 0],
  #[0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 1, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 3, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 1, 3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 3, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0],
  #[12, -4, 4, 4, 8, -4, 1, -1, -1, -2, 1, 1, 1, 2, -1, 1, 2, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 4, 0, 0, 0, 0, -4, 2, 2, 4, -2, 0, 0, 0, 0, 0, 0, 0, 0, 3, -2, -2, -4, 2, 1, 1, -1, 1, -1, 0],
  #[0, 0, 4, 0, 0, 0, 0, -2, 0, 0, 0, 4, 2, 4, -2, 0, 0, 0, 0, 0, 1, 0, 0, 0, -2, -1, 1, 0, 0, 3],
  #[0, 0, 0, 4, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 4, 4, -2, 0, 0, 0, 1, 0, 0, 0, -1, 0, -2, 1, 0],
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 4, 0, 0, 0, 0, -2, 0, 0, 0, 2, 0, 0, 2, -4, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, 0],
  #[0, 0, 0, 0, 0, 0, 1, 2, -1, 1, 2, 4, -2, 2, 4, 1, -1, -2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, -2, 2, 4, 4, -2, 4, 1, -2, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, -1, 2, 0, 0, 12],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, -2, 2, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, -1, 0],
  #[27, 6, -12, 12, -6, 6, 1, -2, 2, -1, 1, 4, -4, 2, -2, 4, -2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 9, 0, 0, 0, 0, 6, -6, 6, -3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, -4, 4, -2, 2, 4, -4, -2, 4, 2, 0],
  #[0, 0, 9, 0, 0, 0, 0, 3, 0, 0, 0, -12, 6, -3, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, -4, 2, 1, 0, 0, 12],
  #[0, 0, 0, 9, 0, 0, 0, 0, 3, 0, 0, 0, -6, 0, 0, 12, -3, 3, 0, 0, 0, 1, 0, 0, 0, -2, 0, 4, 1, 0],
  #[0, 0, 0, 0, 9, 0, 0, 0, 0, 3, 0, 0, 0, -6, 0, 0, 6, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 3, 0, 0, 0, -6, 0, 0, 6, 6, 0, 0, 0, 0, 1, 0, 0, -2, 0, 2, 0]
]

/-- Explicit `30 × 30` inverse of `matA1` modulo `5`. -/
def matB1Mod5 : Array (Array ℕ) :=
#[
  #[0, 0, 0, 3, 0, 3, 0, 1, 4, 3, 3, 3, 3, 1, 0, 1, 1, 1, 1, 0, 4, 0, 3, 4, 0, 3, 1, 2, 1, 3],
  #[1, 4, 3, 1, 0, 1, 2, 3, 2, 4, 4, 2, 2, 0, 2, 3, 4, 1, 1, 4, 3, 0, 0, 3, 1, 3, 4, 2, 4, 4],
  #[2, 0, 2, 0, 0, 0, 1, 0, 4, 0, 3, 2, 0, 1, 2, 4, 1, 2, 1, 0, 0, 2, 2, 3, 3, 4, 2, 0, 1, 3],
  #[4, 0, 0, 2, 0, 0, 3, 0, 3, 2, 3, 3, 0, 1, 2, 4, 3, 2, 2, 2, 0, 4, 4, 2, 2, 2, 2, 3, 4, 4],
  #[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 2, 2, 3, 4, 2, 1, 1, 4, 2, 3, 4, 0, 1, 1, 3, 2, 1, 0, 0, 3, 2, 1, 3, 4, 0],
  #[1, 0, 4, 3, 3, 3, 1, 0, 4, 3, 1, 4, 1, 0, 4, 1, 3, 1, 4, 1, 3, 0, 2, 2, 1, 4, 1, 2, 0, 1],
  #[2, 3, 1, 2, 1, 0, 1, 0, 2, 1, 1, 3, 2, 1, 0, 0, 4, 3, 3, 2, 1, 1, 4, 2, 1, 2, 4, 1, 0, 3],
  #[4, 1, 4, 3, 0, 0, 0, 0, 3, 1, 4, 3, 3, 3, 3, 3, 3, 4, 1, 0, 4, 1, 0, 2, 1, 2, 4, 3, 4, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0],
  #[2, 0, 4, 3, 0, 1, 1, 1, 4, 1, 0, 4, 1, 4, 0, 1, 2, 2, 3, 3, 2, 1, 4, 3, 2, 2, 3, 4, 1, 1],
  #[2, 0, 2, 2, 0, 2, 1, 4, 3, 3, 4, 3, 0, 4, 1, 2, 2, 0, 4, 2, 3, 4, 2, 4, 3, 0, 3, 2, 1, 3],
  #[3, 0, 4, 0, 0, 3, 3, 1, 2, 0, 1, 3, 0, 3, 0, 0, 4, 4, 1, 1, 1, 4, 1, 0, 1, 0, 4, 0, 2, 2],
  #[0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 2, 1, 4, 4, 0, 1, 0, 0, 1, 3, 1, 0, 4, 3, 4, 4, 4, 2, 2, 1, 1, 4, 0, 2, 0],
  #[3, 0, 0, 2, 0, 3, 0, 1, 1, 2, 1, 1, 1, 1, 4, 0, 1, 1, 1, 0, 2, 1, 0, 2, 2, 3, 2, 3, 1, 2],
  #[0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0],
  #[0, 0, 0, 0, 0, 4, 2, 3, 0, 4, 0, 0, 3, 2, 0, 1, 0, 1, 1, 3, 1, 4, 1, 4, 4, 2, 4, 1, 4, 2],
  #[0, 0, 0, 0, 0, 0, 3, 2, 3, 2, 2, 2, 4, 3, 1, 0, 0, 4, 4, 2, 1, 0, 2, 3, 4, 3, 0, 3, 1, 4],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 4, 2, 1, 2, 3, 2, 2, 0, 4, 4, 3, 0, 3, 4, 2, 3, 4, 0, 4],
  #[1, 0, 4, 3, 3, 3, 3, 1, 4, 2, 2, 0, 4, 3, 4, 2, 0, 1, 0, 3, 4, 4, 0, 3, 0, 3, 0, 3, 3, 1],
  #[2, 0, 3, 1, 1, 1, 3, 2, 1, 4, 2, 3, 0, 0, 3, 3, 3, 1, 0, 0, 2, 1, 1, 3, 0, 3, 1, 3, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 1, 0, 1, 0, 3, 3, 0, 4, 0, 0, 1, 2, 4, 1, 4, 0, 2, 2, 0, 1],
  #[1, 4, 3, 1, 1, 4, 0, 3, 2, 3, 4, 4, 1, 0, 2, 2, 4, 2, 0, 4, 0, 1, 0, 0, 0, 3, 2, 3, 4, 4],
  #[4, 1, 4, 3, 2, 1, 3, 2, 3, 3, 0, 3, 0, 1, 3, 4, 4, 3, 0, 2, 3, 0, 0, 3, 2, 0, 0, 1, 2, 4],
  #[2, 0, 4, 3, 0, 1, 0, 2, 3, 2, 1, 1, 3, 3, 3, 1, 2, 1, 0, 4, 0, 1, 0, 0, 4, 1, 3, 3, 4, 2],
  #[4, 1, 1, 2, 0, 1, 2, 2, 1, 2, 4, 4, 2, 2, 1, 3, 2, 2, 0, 0, 0, 4, 2, 2, 4, 1, 1, 3, 3, 4],
  #[4, 0, 3, 1, 0, 2, 0, 4, 0, 2, 3, 2, 2, 1, 4, 0, 4, 1, 0, 3, 1, 4, 4, 0, 2, 2, 3, 3, 3, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 2, 4, 3, 0, 0, 4]
]

/-- Explicit `28 × 28` integer matrix whose `k`-th column gives the degree-`6` monomial
coefficients of `Q_{p_i}² · m_t` for the first 28 Terracini generators (`k = 6i + t`). -/
def matA2 : Array (Array ℤ) :=
#[
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 9, 12, 0, 0, 0, 0, 1, -8, 0, 0, 0, 0, 4, 8, 0, 0, 0, 0],
  #[0, 0, 0, 1, 0, 2, 0, 0, 0, 9, 12, 16, 0, 0, 0, 1, -8, 14, 0, 0, 0, 4, 8, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 2, 0, 0, 0, 0, 12, 16, 8, 0, 0, 0, -8, 14, 8, 0, 0, 0, 8, 0, -4, 0, 0, 0, -4],
  #[0, 0, 0, 2, 0, 1, 0, 0, 0, 16, 8, 4, 0, 0, 0, 14, 8, 1, 0, 0, 0, 0, -4, 1, 0, 0, 0, 8],
  #[0, 0, 0, 0, 1, 0, 0, 0, 0, 8, 4, 0, 0, 0, 0, 8, 1, 0, 0, 0, 0, -4, 1, 0, 0, 0, 0, -8],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4],
  #[0, 0, 1, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 1, 0, 0, -4, 0, 0, 4, 0, 0, 16, 0, 0, 1, 0],
  #[0, 1, 0, 0, 0, 0, 0, 9, 12, 0, 0, 12, 0, 1, -8, 0, -4, 20, 0, 4, 8, 0, 16, 24, 0, 1, -4, 0],
  #[0, 0, 2, 0, 0, 0, 0, 12, 16, 0, 12, 8, 0, -8, 14, -4, 20, -12, 0, 8, 0, 16, 24, 0, 0, -4, 8, -8],
  #[0, 2, 0, 0, 0, 0, 0, 16, 8, 12, 8, 8, 0, 14, 8, 20, -12, -4, 0, 0, -4, 24, 0, -4, 0, 8, -8, 20],
  #[0, 0, 1, 0, 0, 0, 0, 8, 4, 8, 8, 0, 0, 8, 1, -12, -4, 0, 0, -4, 1, 0, -4, 0, 0, -8, 4, -24],
  #[0, 1, 0, 0, 0, 0, 0, 4, 0, 8, 0, 0, 0, 1, 0, -4, 0, 0, 0, 1, 0, -4, 0, 0, 0, 4, 0, 8],
  #[1, 0, 0, 0, 0, 2, 9, 0, 0, 0, 0, 6, 1, 0, -4, 0, 0, 0, 4, 0, 16, 0, 0, 16, 1, 0, -8, 0],
  #[0, 0, 0, 0, 2, 0, 12, 0, 12, 0, 6, 4, -8, -4, 20, 0, 0, 8, 8, 16, 24, 0, 16, 16, -4, -8, 20, 0],
  #[2, 0, 0, 2, 0, 2, 16, 12, 8, 6, 4, 8, 14, 20, -12, 0, 8, 8, 0, 24, 0, 16, 16, 4, 8, 20, -24, 22],
  #[0, 0, 0, 0, 2, 0, 8, 8, 8, 4, 8, 0, 8, -12, -4, 8, 8, 0, -4, 0, -4, 16, 4, 0, -8, -24, 8, -28],
  #[1, 0, 0, 2, 0, 0, 4, 8, 0, 8, 0, 0, 1, -4, 0, 8, 0, 0, 1, -4, 0, 4, 0, 0, 4, 8, 0, 16],
  #[0, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, -4, 0, 0, 0, 0, 8, 16, 0, 16, 0, 0, 0, -8, 0, 22, 0],
  #[0, 2, 0, 0, 0, 0, 12, 6, 4, 0, 0, 4, 20, 0, 8, 0, 8, -8, 24, 16, 16, 0, 0, 0, 20, 22, -28, 0],
  #[0, 0, 2, 0, 0, 0, 8, 4, 8, 0, 4, 0, -12, 8, 8, 8, -8, 0, 0, 16, 4, 0, 0, 0, -24, -28, 16, -24],
  #[0, 2, 0, 0, 0, 0, 8, 8, 0, 4, 0, 0, -4, 8, 0, -8, 0, 0, -4, 4, 0, 0, 0, 0, 8, 16, 0, 12],
  #[2, 0, 0, 0, 0, 1, 6, 0, 0, 0, 0, 1, 0, 0, 8, 0, 0, 4, 16, 0, 0, 0, 0, 0, 22, 0, -24, 0],
  #[0, 0, 0, 0, 1, 0, 4, 0, 4, 0, 1, 0, 8, 8, -8, 0, 4, 0, 16, 0, 0, 0, 0, 0, -28, -24, 12, 0],
  #[2, 0, 0, 1, 0, 0, 8, 4, 0, 1, 0, 0, 8, -8, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 16, 12, 0, 9],
  #[0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 8, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 0, 9, 0],
  #[0, 1, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, -8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 9, 0, 0],
  #[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0]
]

/-- Explicit `28 × 28` inverse of `matA2` modulo `5`. -/
def matB2Mod5 : Array (Array ℕ) :=
#[
  #[3, 3, 2, 1, 2, 3, 1, 3, 1, 0, 0, 2, 1, 1, 1, 3, 0, 4, 2, 0, 4, 3, 3, 0, 4, 3, 2, 1],
  #[0, 1, 0, 3, 2, 4, 2, 4, 4, 4, 4, 3, 0, 1, 2, 0, 0, 0, 0, 1, 0, 4, 1, 0, 4, 0, 4, 4],
  #[3, 3, 3, 4, 1, 2, 2, 2, 2, 0, 3, 4, 0, 2, 1, 2, 3, 0, 2, 4, 1, 1, 2, 4, 4, 4, 2, 2],
  #[1, 0, 2, 1, 4, 3, 1, 1, 2, 4, 0, 0, 2, 0, 3, 1, 0, 2, 1, 0, 3, 4, 4, 4, 4, 3, 3, 0],
  #[0, 1, 3, 1, 4, 3, 0, 1, 2, 4, 3, 1, 2, 4, 4, 3, 1, 0, 0, 4, 4, 2, 1, 0, 3, 2, 3, 2],
  #[4, 1, 2, 4, 0, 2, 4, 0, 2, 4, 4, 4, 2, 3, 4, 2, 0, 0, 4, 3, 0, 1, 3, 1, 0, 0, 0, 2],
  #[0, 3, 3, 0, 4, 1, 2, 1, 3, 3, 0, 2, 3, 1, 4, 1, 3, 0, 4, 1, 0, 0, 1, 2, 0, 3, 2, 0],
  #[0, 1, 0, 1, 3, 2, 0, 0, 3, 2, 4, 4, 4, 0, 3, 1, 3, 1, 1, 1, 4, 4, 0, 3, 0, 2, 0, 2],
  #[2, 3, 0, 2, 0, 2, 3, 2, 0, 3, 4, 2, 4, 4, 3, 2, 3, 4, 3, 4, 0, 4, 1, 4, 0, 4, 2, 1],
  #[2, 0, 4, 0, 0, 3, 2, 1, 4, 2, 4, 4, 4, 2, 1, 2, 4, 4, 0, 2, 1, 1, 2, 2, 2, 4, 3, 2],
  #[2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 2, 0, 0, 4, 0, 4, 1, 3, 2, 2, 1, 3, 4, 4, 1, 1, 4, 0],
  #[2, 3, 1, 2, 0, 0, 2, 0, 3, 2, 3, 1, 4, 1, 2, 2, 1, 3, 3, 1, 2, 4, 0, 2, 2, 0, 2, 3],
  #[4, 0, 0, 4, 4, 4, 3, 1, 1, 0, 2, 3, 1, 3, 0, 4, 1, 3, 1, 0, 2, 4, 3, 1, 0, 0, 1, 0],
  #[0, 1, 4, 1, 4, 4, 0, 3, 3, 0, 1, 4, 2, 3, 0, 2, 3, 4, 2, 1, 0, 1, 3, 2, 1, 4, 4, 1],
  #[0, 4, 4, 0, 4, 2, 3, 0, 3, 0, 0, 0, 3, 2, 0, 0, 2, 1, 2, 0, 0, 1, 4, 0, 3, 1, 2, 3],
  #[2, 2, 2, 3, 2, 4, 2, 2, 2, 0, 3, 2, 4, 3, 4, 4, 2, 0, 1, 3, 4, 1, 3, 1, 4, 1, 0, 0],
  #[3, 3, 3, 2, 1, 0, 4, 3, 4, 0, 4, 3, 3, 1, 4, 2, 0, 3, 0, 3, 1, 1, 4, 0, 1, 2, 2, 2],
  #[1, 3, 0, 0, 2, 3, 3, 1, 0, 0, 3, 1, 4, 1, 4, 4, 1, 2, 0, 3, 4, 4, 2, 4, 1, 0, 1, 3],
  #[0, 3, 4, 3, 2, 4, 3, 3, 0, 4, 4, 2, 1, 3, 3, 2, 3, 3, 3, 2, 1, 2, 0, 0, 4, 4, 3, 2],
  #[4, 1, 2, 0, 3, 2, 3, 2, 3, 3, 3, 2, 3, 1, 1, 1, 4, 1, 0, 4, 0, 0, 0, 2, 0, 0, 0, 1],
  #[0, 1, 2, 4, 0, 4, 1, 1, 4, 0, 2, 3, 2, 1, 2, 4, 2, 1, 3, 2, 1, 3, 1, 4, 2, 3, 0, 4],
  #[4, 0, 2, 3, 2, 4, 2, 2, 2, 3, 4, 4, 0, 1, 4, 0, 4, 0, 1, 0, 4, 4, 3, 4, 2, 3, 2, 4],
  #[3, 2, 3, 2, 3, 3, 1, 3, 2, 3, 4, 0, 2, 4, 3, 0, 4, 2, 2, 3, 2, 4, 0, 2, 1, 3, 4, 2],
  #[2, 1, 1, 2, 2, 0, 0, 1, 4, 2, 4, 4, 2, 3, 1, 4, 0, 4, 1, 0, 2, 1, 0, 3, 4, 0, 4, 2],
  #[4, 1, 0, 2, 2, 0, 0, 3, 3, 3, 3, 1, 3, 4, 0, 0, 2, 1, 0, 1, 2, 4, 1, 1, 4, 1, 3, 0],
  #[1, 0, 3, 0, 4, 4, 1, 3, 4, 4, 2, 4, 2, 1, 1, 1, 3, 0, 2, 2, 2, 3, 0, 3, 1, 2, 0, 0],
  #[1, 3, 4, 0, 1, 4, 1, 0, 0, 1, 1, 1, 2, 2, 4, 1, 4, 3, 1, 4, 4, 0, 4, 2, 0, 2, 3, 0],
  #[0, 2, 2, 2, 3, 3, 2, 4, 2, 0, 3, 2, 2, 2, 0, 3, 2, 3, 3, 1, 0, 3, 3, 2, 3, 3, 2, 2]
]

/-- Six `{0, 1}` symmetric `3 × 3` matrices whose complete-conics images sum to `matS`
with `det(matS) = -2 ≠ 0`. -/
def conicPtsInt : Array (Array ℤ) :=
#[
  #[0, 0, 0, 1, 0, 1],
  #[1, 0, 0, 0, 0, 1],
  #[1, 0, 0, 1, 0, 0],
  #[0, 1, 0, 0, 0, 1],
  #[0, 0, 1, 1, 0, 0],
  #[1, 0, 0, 0, 1, 0]
]

/-- Sum `∑_{r=0}^5 Φ(conicPtsInt[r]) ∈ Mat_{6×6}(ℤ)`. -/
def matS : Array (Array ℤ) :=
#[
  #[-1, 0, 0, 1, -1, 1],
  #[0, -1, 0, 0, 0, -1],
  #[0, 0, -1, -1, 0, 0],
  #[1, 0, -1, -1, 0, 1],
  #[-1, 0, 0, 0, -1, 0],
  #[1, -1, 0, 1, 0, -1]
]

/-- Explicit `6 × 6` inverse of `matS` modulo `3`. -/
def matSInvMod3 : Array (Array ℕ) :=
#[
  #[1, 1, 1, 2, 2, 2],
  #[1, 0, 2, 1, 2, 2],
  #[1, 2, 0, 2, 2, 1],
  #[2, 1, 2, 1, 1, 2],
  #[2, 2, 2, 1, 0, 1],
  #[2, 2, 1, 2, 1, 1]
]

/-- Fast kernel-decidable check that `(A mod p) * B ≡ I (mod p)` for square arrays. -/
def checkMatMulMod (n p : ℕ) (A : Array (Array ℤ)) (B : Array (Array ℕ)) : Bool :=
  (List.range n).all fun i ↦
    (List.range n).all fun j ↦
      let rowA := A.getD i #[]
      let s : ℤ := (List.range n).foldl (fun acc k ↦
        acc + (rowA.getD k 0) * ((B.getD k #[]).getD j 0 : ℤ)) 0
      (s % (p : ℤ)) == (if i == j then (1 : ℤ) else 0)

lemma check_A1_B1_mod5 : checkMatMulMod 30 5 matA1 matB1Mod5 = true := by decide

lemma check_A2_B2_mod5 : checkMatMulMod 28 5 matA2 matB2Mod5 = true := by decide

lemma check_S_SInv_mod3 : checkMatMulMod 6 3 matS matSInvMod3 = true := by decide

/-- If `A : Matrix (Fin n) (Fin n) ℤ` has a right inverse modulo `p ≥ 2`, then
`det(A_ℂ) ≠ 0`. -/
lemma det_map_complex_ne_zero_of_mod_inv {n p : ℕ} [NeZero p] (hp : 1 < p)
    (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin n) (ZMod p))
    (hAB : A.map (Int.cast : ℤ → ZMod p) * B = 1) :
    (A.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
  have hdet1 : (A.map (Int.cast : ℤ → ZMod p)).det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hne0_zmod : (A.map (Int.cast : ℤ → ZMod p)).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet1
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
    exact zero_ne_one hdet1
  have hcast : ((A.det : ℤ) : ZMod p) = (A.map (Int.cast : ℤ → ZMod p)).det := by
    simpa using (Int.castRingHom (ZMod p)).map_det A
  have hdet_int : A.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hcast
    exact hne0_zmod hcast.symm
  have hcastC : ((A.det : ℤ) : ℂ) = (A.map (Int.cast : ℤ → ℂ)).det := by
    simpa using (Int.castRingHom ℂ).map_det A
  rw [← hcastC]
  exact Int.cast_ne_zero.mpr hdet_int


/-- Upper-triangular degree-2 exponent triples `(e₀, e₁, e₂)` for `u₀, …, u₅`. -/
def mon2Exp (s : Fin 6) : ℕ × ℕ × ℕ :=
  match s with
  | ⟨0, _⟩ => (2, 0, 0)
  | ⟨1, _⟩ => (1, 1, 0)
  | ⟨2, _⟩ => (1, 0, 1)
  | ⟨3, _⟩ => (0, 2, 0)
  | ⟨4, _⟩ => (0, 1, 1)
  | ⟨5, _⟩ => (0, 0, 2)

/-- Scaling factor in `Q_v(x) = ∑ s, (qScale s * v s) * x^{mon2Exp s}` (`1` on diagonal, `2` off-diagonal). -/
def qScale (s : Fin 6) : ℤ :=
  match s with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 1

/-- Computable entry of the `30 × 30` partial-derivative matrix at row `row = 6*i + r`, col `j`. -/
def pderivEntryInt (row col : ℕ) : ℤ :=
  let i := row / 6
  let r := row % 6
  let v := witnessPtsInt.getD i #[]
  let k := (pivCols30.getD col 0).val
  let (a, b, c) := mon3Triples.getD k (0, 0, 0)
  (if a.val == r then v.getD b.val 0 * v.getD c.val 0 else 0) +
  (if b.val == r then v.getD a.val 0 * v.getD c.val 0 else 0) +
  (if c.val == r then v.getD a.val 0 * v.getD b.val 0 else 0)

def checkMatA1Entries : Bool :=
  (List.range 30).all fun row ↦
    (List.range 30).all fun col ↦
      (matA1.getD row #[]).getD col 0 == pderivEntryInt row col

lemma check_matA1_entries : checkMatA1Entries = true := by decide

/-- Computable entry of the `28 × 28` Terracini generator matrix: coefficient of `mon6Exps[m]`
in `Q_{p_{k/6}}² · mon2(k % 6)`. -/
def terraciniEntryInt (m k : ℕ) : ℤ :=
  let i := k / 6
  let t : Fin 6 := ⟨k % 6, Nat.mod_lt _ (by decide)⟩
  let v := witnessPtsInt.getD i #[]
  let target := mon6Exps.getD m (0, 0, 0)
  let (et0, et1, et2) := mon2Exp t
  (List.finRange 6).foldl (fun acc1 s1 ↦
    let (e10, e11, e12) := mon2Exp s1
    let c1 := qScale s1 * v.getD s1.val 0
    (List.finRange 6).foldl (fun acc2 s2 ↦
      let (e20, e21, e22) := mon2Exp s2
      let c2 := qScale s2 * v.getD s2.val 0
      if (e10 + e20 + et0, e11 + e21 + et1, e12 + e22 + et2) == target then
        acc2 + c1 * c2
      else acc2) acc1) 0

def checkMatA2Entries : Bool :=
  (List.range 28).all fun m ↦
    (List.range 28).all fun k ↦
      (matA2.getD m #[]).getD k 0 == terraciniEntryInt m k

lemma check_matA2_entries : checkMatA2Entries = true := by decide

/-- Computable upper-triangular adjugate entries of symmetric `3 × 3` matrix `v`. -/
def adjEntryInt (v : Array ℤ) (b : ℕ) : ℤ :=
  let v0 := v.getD 0 0
  let v1 := v.getD 1 0
  let v2 := v.getD 2 0
  let v3 := v.getD 3 0
  let v4 := v.getD 4 0
  let v5 := v.getD 5 0
  match b with
  | 0 => v3 * v5 - v4 * v4
  | 1 => v2 * v4 - v1 * v5
  | 2 => v1 * v4 - v2 * v3
  | 3 => v0 * v5 - v2 * v2
  | 4 => v1 * v2 - v0 * v4
  | 5 => v0 * v3 - v1 * v1
  | _ => 0

def conicSumEntryInt (a b : ℕ) : ℤ :=
  (List.range 6).foldl (fun acc r ↦
    let v := conicPtsInt.getD r #[]
    acc + v.getD a 0 * adjEntryInt v b) 0

def checkMatSEntries : Bool :=
  (List.range 6).all fun a ↦
    (List.range 6).all fun b ↦
      (matS.getD a #[]).getD b 0 == conicSumEntryInt a b

lemma check_matS_entries : checkMatSEntries = true := by decide

/-- Verification that `mon6Preimage[m]` maps to `mon6Exps[m]` under Veronese pullback. -/
def checkMon6Preimage : Bool :=
  (List.range 28).all fun m ↦
    let k := (mon6Preimage.getD m 0).val
    let (a, b, c) := mon3Triples.getD k (0, 0, 0)
    let (ea0, ea1, ea2) := mon2Exp a
    let (eb0, eb1, eb2) := mon2Exp b
    let (ec0, ec1, ec2) := mon2Exp c
    (ea0 + eb0 + ec0, ea1 + eb1 + ec1, ea2 + eb2 + ec2) == mon6Exps.getD m (0, 0, 0)

lemma check_mon6_preimage : checkMon6Preimage = true := by decide

/-- Helper: extract pointwise equality from `checkMatMulMod n p A B = true`. -/
lemma foldl_add_eq_sum {n : ℕ} (f : ℕ → ℤ) :
    ∀ init : ℤ, (List.range n).foldl (fun acc k ↦ acc + f k) init =
      init + ∑ k : Fin n, f k.val := by
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    simp [add_assoc]

lemma checkMatMulMod_spec {n p : ℕ} [NeZero p]
    (A : Array (Array ℤ)) (B : Array (Array ℕ))
    (h : checkMatMulMod n p A B = true) :
    (Matrix.of (fun i j : Fin n ↦ ((A.getD i.val #[]).getD j.val 0 : ℤ))).map
        (Int.cast : ℤ → ZMod p) *
      Matrix.of (fun i j : Fin n ↦ (((B.getD i.val #[]).getD j.val 0 : ℕ) : ZMod p)) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
  have h1 := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
  simp only [beq_iff_eq] at h2
  rw [foldl_add_eq_sum (fun k ↦ (A.getD i.val #[]).getD k 0 * ((B.getD k #[]).getD j.val 0 : ℤ)) 0,
    zero_add] at h2
  have hcast := congrArg (Int.cast : ℤ → ZMod p) h2
  rw [ZMod.intCast_mod] at hcast
  push_cast at hcast
  by_cases hij : i = j
  · subst hij
    simpa using hcast
  · have hij' : i.val ≠ j.val := fun heq ↦ hij (Fin.ext heq)
    simpa [hij, hij'] using hcast

/-- Count occurrences of `r : Fin 6` in a degree-3 monomial triple `(a, b, c)`. -/
def tripleCount (t : Fin 6 × Fin 6 × Fin 6) (r : Fin 6) : ℕ :=
  (if t.1 == r then 1 else 0) + (if t.2.1 == r then 1 else 0) + (if t.2.2 == r then 1 else 0)

def checkMon3Inj : Bool :=
  (List.finRange 56).all fun j ↦
    (List.finRange 56).all fun k ↦
      if (List.finRange 6).all (fun r ↦
        tripleCount (mon3Triples.getD j.val (0, 0, 0)) r ==
        tripleCount (mon3Triples.getD k.val (0, 0, 0)) r)
      then j == k
      else true

lemma check_mon3_inj : checkMon3Inj = true := by decide

def checkMon3Surj : Bool :=
  (List.range 4).all fun c0 ↦
    (List.range 4).all fun c1 ↦
      (List.range 4).all fun c2 ↦
        (List.range 4).all fun c3 ↦
          (List.range 4).all fun c4 ↦
            (List.range 4).all fun c5 ↦
              if c0 + c1 + c2 + c3 + c4 + c5 == 3 then
                let cs := #[c0, c1, c2, c3, c4, c5]
                (List.finRange 56).any fun k ↦
                  (List.finRange 6).all fun r ↦
                    tripleCount (mon3Triples.getD k.val (0, 0, 0)) r == cs.getD r.val 0
              else true

lemma check_mon3_surj : checkMon3Surj = true := by decide

def checkMon6Inj : Bool :=
  (List.finRange 28).all fun m1 ↦
    (List.finRange 28).all fun m2 ↦
      if mon6Exps.getD m1.val (0, 0, 0) == mon6Exps.getD m2.val (0, 0, 0)
      then m1 == m2
      else true

lemma check_mon6_inj : checkMon6Inj = true := by decide

def checkMon6Sum : Bool :=
  (List.finRange 28).all fun m ↦
    let (a, b, c) := mon6Exps.getD m.val (0, 0, 0)
    a + b + c == 6

lemma check_mon6_sum : checkMon6Sum = true := by decide

def checkMon6Surj : Bool :=
  (List.range 7).all fun a ↦
    (List.range 7).all fun b ↦
      (List.range 7).all fun c ↦
        if a + b + c == 6 then
          (List.finRange 28).any fun m ↦ mon6Exps.getD m.val (0, 0, 0) == (a, b, c)
        else true

lemma check_mon6_surj : checkMon6Surj = true := by decide

lemma foldl_finRange_add_eq_sum {n : ℕ} (f : Fin n → ℤ) :
    ∀ init : ℤ, (List.finRange n).foldl (fun acc s ↦ acc + f s) init =
      init + ∑ s : Fin n, f s := by
  intro init
  have h1 : ∀ (l : List (Fin n)) (a : ℤ),
      l.foldl (fun acc s ↦ acc + f s) a = a + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  rw [h1, Fin.sum_univ_def]

lemma foldl_finRange_cond_eq_sum {n : ℕ} (P : Fin n → Bool) (f : Fin n → ℤ) :
    ∀ init : ℤ, (List.finRange n).foldl (fun acc s ↦ if P s then acc + f s else acc) init =
      init + ∑ s : Fin n, if P s then f s else 0 := by
  intro init
  have h1 : ∀ (l : List (Fin n)) (a : ℤ),
      l.foldl (fun acc s ↦ if P s then acc + f s else acc) a =
        a + (l.map (fun s ↦ if P s then f s else 0)).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      cases P x <;> simp [ih, add_assoc]
  rw [h1, Fin.sum_univ_def]

end CasarottiPostinghel

end
