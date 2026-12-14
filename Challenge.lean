module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace CasarottiPostinghel

/-- Symmetric `3 × 3` complex matrix represented by its `6` upper-triangular entries
`(A₀₀, A₀₁, A₀₂, A₁₁, A₁₂, A₂₂)`. -/
def symMat (v : Fin 6 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![v 0, v 1, v 2;
     v 1, v 3, v 4;
     v 2, v 4, v 5]

/-- Extraction of the `6` upper-triangular entries `(M₀₀, M₀₁, M₀₂, M₁₁, M₁₂, M₂₂)` of a
`3 × 3` complex matrix. -/
def vecSym (M : Matrix (Fin 3) (Fin 3) ℂ) : Fin 6 → ℂ :=
  ![M 0 0, M 0 1, M 0 2, M 1 1, M 1 2, M 2 2]

/-- The ternary quadratic form `Q_v(x₀, x₁, x₂) = xᵀ A(v) x ∈ ℂ[x₀, x₁, x₂]₂` associated to
`v : Fin 6 → ℂ`. -/
noncomputable def quadric (v : Fin 6 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C (v 0) * MvPolynomial.X 0 ^ 2 +
  MvPolynomial.C (2 * v 1) * MvPolynomial.X 0 * MvPolynomial.X 1 +
  MvPolynomial.C (2 * v 2) * MvPolynomial.X 0 * MvPolynomial.X 2 +
  MvPolynomial.C (v 3) * MvPolynomial.X 1 ^ 2 +
  MvPolynomial.C (2 * v 4) * MvPolynomial.X 1 * MvPolynomial.X 2 +
  MvPolynomial.C (v 5) * MvPolynomial.X 2 ^ 2

/-- Affine cone of the Veronese surface `V_{2,2} = ν₂(ℙ²) ⊂ ℙ⁵`: sends `a ∈ ℂ³` to the
upper-triangular entries of the rank-`≤ 1` symmetric matrix `a aᵀ`, corresponding to
`(a₀ x₀ + a₁ x₁ + a₂ x₂)²`. -/
def veronesePt (a : Fin 3 → ℂ) : Fin 6 → ℂ :=
  ![a 0 * a 0, a 0 * a 1, a 0 * a 2, a 1 * a 1, a 1 * a 2, a 2 * a 2]

/-- Homogeneous cubics on `ℙ⁵`, i.e., `H⁰(ℙ⁵, 𝒪_{ℙ⁵}(3)) = ℂ[u₀, …, u₅]₃` (dimension `56`). -/
noncomputable def HomogCubics6 : Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3

/-- Homogeneous ternary sextics `R₆ = ℂ[x₀, x₁, x₂]₆` (dimension `28`). -/
noncomputable def HomogSextics3 : Submodule ℂ (MvPolynomial (Fin 3) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 6

/-- The degree-`3` homogeneous ideal `I(V_{2,2})₃ = H⁰(ℙ⁵, 𝒪_{ℙ⁵}(3) ⊗ ℐ_{V_{2,2}})` of cubics
in `ℙ⁵` vanishing identically on the Veronese surface `V_{2,2}`. -/
noncomputable def idealV22Cubics : Submodule ℂ (MvPolynomial (Fin 6) ℂ) where
  carrier := {F | F ∈ HomogCubics6 ∧ ∀ a : Fin 3 → ℂ, MvPolynomial.eval (veronesePt a) F = 0}
  add_mem' {F G} hF hG :=
    ⟨HomogCubics6.add_mem hF.1 hG.1, fun a ↦ by simp [hF.2 a, hG.2 a]⟩
  zero_mem' := ⟨HomogCubics6.zero_mem, fun _ ↦ by simp⟩
  smul_mem' c {F} hF :=
    ⟨HomogCubics6.smul_mem c hF.1, fun a ↦ by simp [hF.2 a]⟩

/-- Ambient linear system `ℒ_{5, ν₃(ℙ⁵)} = H⁰(ℙ⁵, 𝒪_{ℙ⁵}(3) ⊗ ℐ_{p₁²,…,p₅²})` of cubics on `ℙ⁵`
singular at `p₀, …, p₄`. -/
noncomputable def linearSystemAmbient (p : Fin 5 → Fin 6 → ℂ) :
    Submodule ℂ (MvPolynomial (Fin 6) ℂ) where
  carrier := {F | F ∈ HomogCubics6 ∧
    ∀ i : Fin 5, MvPolynomial.eval (p i) F = 0 ∧
      ∀ r : Fin 6, MvPolynomial.eval (p i) (MvPolynomial.pderiv r F) = 0}
  add_mem' {F G} hF hG :=
    ⟨HomogCubics6.add_mem hF.1 hG.1, fun i ↦
      ⟨by simp [(hF.2 i).1, (hG.2 i).1],
       fun r ↦ by simp [map_add, (hF.2 i).2 r, (hG.2 i).2 r]⟩⟩
  zero_mem' := ⟨HomogCubics6.zero_mem, fun _ ↦ ⟨by simp, fun _ ↦ by simp⟩⟩
  smul_mem' c {F} hF :=
    ⟨HomogCubics6.smul_mem c hF.1, fun i ↦
      ⟨by simp [(hF.2 i).1],
       fun r ↦ by simp [(hF.2 i).2 r]⟩⟩

/-- Casarotti–Postinghel linear system `ℒ₅(V_{2,2}, 2⁵) = H⁰(ℙ⁵, 𝒪_{ℙ⁵}(3) ⊗ ℐ_{V_{2,2}} ⊗ ℐ_{p₁²,…,p₅²})`
of cubics in `ℙ⁵` containing `V_{2,2}` and singular at `p₀, …, p₄`. -/
noncomputable def linearSystemV22 (p : Fin 5 → Fin 6 → ℂ) :
    Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
  idealV22Cubics ⊓ linearSystemAmbient p

/-- Terracini affine tangent span `∑_{i=1}^5 Q_{p_i}² · R₂ ⊆ R₆` of the `5`-secant variety
`Sec₅(V_{2,2}³)` at `[Q_{p_0}³], …, [Q_{p_4}³]`. -/
noncomputable def terraciniSecant5 (p : Fin 5 → Fin 6 → ℂ) :
    Submodule ℂ (MvPolynomial (Fin 3) ℂ) :=
  Submodule.span ℂ {P | ∃ (i : Fin 5) (w : Fin 6 → ℂ), P = quadric (p i) ^ 2 * quadric w}

/-- The complete conics map `Φ(A) = vec(A) · vec(adj A)ᵀ ∈ Mat_{6×6}(ℂ)` realizing the projection
`π_𝔽|_X : ℙ⁵ ⇢ ℙ(I(V_{2,2})₃*) = ℙ²⁷`. -/
def completeConicMap (v : Fin 6 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.vecMulVec v (vecSym (Matrix.adjugate (symMat v)))

/-- Counterexample to Propositions `2.15` (`\label{E,F}`) and `2.16`
(`\label{identifiability tool proposition}`) of Casarotti–Postinghel
(*Proc. Lond. Math. Soc.* (3) 128 (2024), `arXiv:2301.05276`) at `(n, d, k, h) = (2, 2, 3, 5)`:

1. `dim H⁰(ℙ⁵, 𝒪(3)) = 56`, `dim ℂ[x₀, x₁, x₂]₆ = 28`, and `dim I(V_{2,2})₃ = 28`.
2. For EVERY `5`-tuple `p : Fin 5 → Fin 6 → ℂ`, `dim ℒ₅(V_{2,2}, 2⁵)(p) ≥ 1`, exceeding the
   expected dimension `max(0, 28 - 5 · 6) = 0`.
3. There exists an explicit `5`-tuple of invertible symmetric matrices `p` at which simultaneously
   `ℒ_{5, ν₃(ℙ⁵)}(p)` has expected dimension `56 - 5 · 6 = 26` and the Terracini tangent space
   `∑_{i=1}^5 Q_{p_i}² · R₂` fills all of `R₆` (so `Sec₅(V_{2,2}³) = ℙ²⁷` has expected dimension `27`).
4. Every `5`-term linear combination of points on the complete conics image `Φ(A) = vec(A) vec(adj A)ᵀ`
   has determinant `0`, whereas a linear combination of image points in `Span(im Φ)` has nonzero
   determinant, certifying that `Sec₅(π_𝔽(X)) ⊂ {det = 0} ⊊ ℙ²⁷` is defective. -/
theorem counterexample_transfer_propositions :
    Module.finrank ℂ HomogCubics6 = 56 ∧
    Module.finrank ℂ HomogSextics3 = 28 ∧
    Module.finrank ℂ idealV22Cubics = 28 ∧
    (∀ p : Fin 5 → Fin 6 → ℂ, 1 ≤ Module.finrank ℂ (linearSystemV22 p)) ∧
    (∃ p : Fin 5 → Fin 6 → ℂ,
      (∀ i : Fin 5, (symMat (p i)).det ≠ 0) ∧
      Module.finrank ℂ (linearSystemAmbient p) = 26 ∧
      terraciniSecant5 p = HomogSextics3) ∧
    (∀ (c : Fin 5 → ℂ) (q : Fin 5 → Fin 6 → ℂ),
      (∑ i : Fin 5, c i • completeConicMap (q i)).det = 0) ∧
    (∃ (m : ℕ) (c : Fin m → ℂ) (q : Fin m → Fin 6 → ℂ),
      (∑ i : Fin m, c i • completeConicMap (q i)).det ≠ 0) := by
  sorry

end CasarottiPostinghel

end
