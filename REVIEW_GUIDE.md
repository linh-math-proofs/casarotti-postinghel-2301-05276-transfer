# Review guide: A Counterexample to the Secant-Transfer Propositions of Casarotti and Postinghel

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25203967](https://doi.org/10.5281/zenodo.25203967)
- **Source problem:** [arXiv:2301.05276](https://arxiv.org/abs/2301.05276)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 124 | `076578bd7f24fa9a238fde62969356102fd2d9ccbcc0f51663d1b2e233c61b00` |
| [`Defs.lean`](Defs.lean) | 96 | `8dbcc5ea3c37681f4ec493a5f52b14856269ee4aab013d06be0eb0a60fdaacba` |
| [`comparator.json`](comparator.json) | 13 | `6f1f6e72ba7d24c87b22ed1874076235afd4a49a8dd5ea591234e3120fa5aeaf` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `CasarottiPostinghel.counterexample_transfer_propositions`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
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
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `CasarottiPostinghel.symMat` | Symmetric 3×3 matrix A with upper-triangular coordinates (A00, A01, A02, A11, A12, A22) on P^5 = P(R_2) |
| `CasarottiPostinghel.quadric` | Ternary quadric Q_A(x) = x^T A x in R_2 = C[x0,x1,x2]_2 |
| `CasarottiPostinghel.veronesePt` | Affine cone over the Veronese surface V_{2,2} (rank-one matrices a a^T, i.e. squares of linear forms) |
| `CasarottiPostinghel.HomogCubics6` | Cubic forms on P^5, H^0(P^5, O(3)), dimension 56 |
| `CasarottiPostinghel.HomogSextics3` | Ternary sextics R_6, dimension 28 |
| `CasarottiPostinghel.idealV22Cubics` | I(V_{2,2})_3, cubics vanishing on the Veronese surface (dimension 28) |
| `CasarottiPostinghel.linearSystemAmbient` | L_{5,X} for X = ν_3(P^5): cubics on P^5 singular at p_1, …, p_5 |
| `CasarottiPostinghel.linearSystemV22` | L_5(V_{2,2}, 2^5): cubics containing V_{2,2} and singular at p_1, …, p_5 |
| `CasarottiPostinghel.terraciniSecant5` | Terracini span m(T) = Σ_i G_i^2 · R_2 in R_6 for Sec_5(V^3_{2,2}) |
| `CasarottiPostinghel.completeConicMap` | Φ(A) = vec(A) vec(adj A)^T, the complete-conics model of the projection π_F restricted to X |
| `CasarottiPostinghel.adjPoly` | The six 2×2 minors adj_1, …, adj_6 (entries of adj A), quadrics through V_{2,2} |
| `CasarottiPostinghel.finrank_linearSystemV22_pos` | Proposition 2 (the reducible cubic L·Q lies in L_5(V_{2,2}, 2^5) for every five points) |
| `CasarottiPostinghel.witnessPt` | The explicit witness matrices A_1, …, A_5 of Proposition 3 |
| `CasarottiPostinghel.counterexample_transfer_propositions` | Theorem 1 (concrete content refuting Propositions 2.15 and 2.16 of the source paper) |

- **Formalized scope:** In explicit coordinates on symmetric 3×3 complex matrices (P^5 = P(C[x0,x1,x2]_2)), proves the conjunction: dim C[u0..u5]_3 = 56; dim C[x0,x1,x2]_6 = 28; dim I(V_{2,2})_3 = 28; for EVERY 5-tuple p of points of C^6, the space of cubics vanishing on the Veronese surface and singular at the p_i has dimension at least 1; there is an explicit 5-tuple of invertible symmetric matrices at which the space of cubics singular at the p_i has dimension exactly 26 and the Terracini span of Q_{p_i}^2·R_2 equals all of R_6; every linear combination of 5 matrices vec(A)·vec(adj A)^T has determinant 0; and some linear combination of such matrices has nonzero determinant. Checked with only the standard axioms propext, Quot.sound, Classical.choice.
- **Mechanization boundary:** Formalized in Lean (standard axioms, Comparator –paranoid): the dimension counts 56, 28 and dim I(V_{2,2})_3 = 28; the universal lower bound dim L_5(V_{2,2}, 2^5) ≥ 1 for all 5-tuples; the explicit-witness facts dim L_{5,ν_3(P^5)} = 26 and Σ G_i^2 R_2 = R_6 (via explicit inverses modulo 5 of maximal minors); and the determinantal statements for the complete-conics map. Prose only: the setup identifying the projections π_E and π_F of ν_3(P^5) with G ↦ G^3 and with the map given by |I(V_{2,2})_3|, generic finiteness of both projections, Terracini's lemma, passage from the witness to general points, the derivation that Propositions 2.15 and 2.16 fail, and the analysis of the flawed rank–nullity step. Companion script only: dim L_5(V_{2,2}, 2^5) = 1 at the witness and the spanning of I(V_{2,2})_3 by the 36 cubics A_a·adj_b.
- **Statement divergences from source paper:** Propositions 2.15 and 2.16 of the source paper are not themselves formalized; the Lean theorem states the concrete linear-algebra facts that refute them. Passing from the explicit witness to general points (upper semicontinuity, dominance of the secant map), Terracini's lemma, generic finiteness of the projections, and the identification of the projected linear system with L_5(V_{2,2}, 2^5) (Lemma 2.12 of the source paper) are proved in prose. Dimensions are vector-space dimensions of sections (the source paper's projective expected dimension -1 corresponds to 0). The exact value dim L_5(V_{2,2}, 2^5) = 1 at general points is checked only by an exact-integer companion script.

## 3. Proof architecture and module map

Certificates.lean holds integer data (witness matrices, monomial tables, coefficient matrices and their inverses modulo 5 or 3) checked by decide. Solution.lean builds monomial-basis coordinate isomorphisms for cubics in six variables and ternary sextics, computes dim I(V_{2,2})_3 = 28 through the surjective Veronese pullback, and proves universal defectivity by building L·Q from kernel vectors of 5×6 matrices. It then transfers the modular rank certificates to complex ranks for the witness and proves the rank-five bound for sums of five complete-conic matrices. The main theorem assembles these seven facts.

Total Lean source: **4 modules** (**1,641 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Certificates.lean`](Certificates.lean) | 482 | `witnessPtsInt` (L14), `mon3Triples` (L25), `mon6Exps` (L30), `mon6Preimage` (L35), `pivCols30` (L39), `matA1` (L44), +40 more |
| [`Challenge.lean`](Challenge.lean) | 124 | `symMat` (L16), `vecSym` (L23), `quadric` (L28), `veronesePt` (L39), `HomogCubics6` (L43), `HomogSextics3` (L47), +6 more |
| [`Defs.lean`](Defs.lean) | 96 | `symMat` (L16), `vecSym` (L23), `quadric` (L28), `veronesePt` (L39), `HomogCubics6` (L43), `HomogSextics3` (L47), +5 more |
| [`Solution.lean`](Solution.lean) | 939 | 1. Monomial Bases for `HomogCubics6` (dim 56) and `HomogSextics3` (dim 28) — `mon3Finsupp` (L25), `mon3Finsupp_apply` (L29), `mon3Finsupp_degree` (L35), `mon3Finsupp_injective` (L41), `mon3Finsupp_surjective` (L54), `toCoordCubics` (L84), +41 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=4 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms CasarottiPostinghel.counterexample_transfer_propositions'
```
