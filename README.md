# A Counterexample to the Secant-Transfer Propositions of Casarotti and Postinghel

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/casarotti-postinghel-2301-05276-transfer/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/casarotti-postinghel-2301-05276-transfer/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25203967](https://doi.org/10.5281/zenodo.25203967)  
**Source Problem:** [arXiv:2301.05276](https://arxiv.org/abs/2301.05276)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/casarotti-postinghel-2301-05276-transfer/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/casarotti-postinghel-2301-05276-transfer/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25203967)

Casarotti and Postinghel (Proc. London Math. Soc. 2024; arXiv:2301.05276) deduce the secant non-defectivity of the variety of k-th powers of degree-d forms from the expected dimension of a linear system of degree-k hypersurfaces that contain the Veronese variety and are double at general points. The bridge is their Proposition 2.16, which is derived from a general projection statement, Proposition 2.15. We show that both propositions are false as stated. Take ternary quadrics, cubes and five points, (n, d, k, h) = (2, 2, 3, 5). The 5-secant variety of the variety of cubes of ternary quadrics fills P^27, as expected. But for every five points of P^5, the linear system of cubics that contain the Veronese surface and are singular at the points has expected dimension 0 and still contains the reducible cubic L·Q, where L is a hyperplane through the points and Q is a quadric through the Veronese surface and the points. We also identify the step that fails in the published proof: a rank–nullity argument that misidentifies the image of a projection. The direction of Proposition 2.16 used for the main theorem is not refuted, but its only published proof is this step.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 4 Lean modules (1,641 lines total), including the 124-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (124 lines, SHA-256 `076578bd7f24fa9a…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `CasarottiPostinghel.counterexample_transfer_propositions` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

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

**Scope:** In explicit coordinates on symmetric 3×3 complex matrices (P^5 = P(C[x0,x1,x2]_2)), proves the conjunction: dim C[u0..u5]_3 = 56; dim C[x0,x1,x2]_6 = 28; dim I(V_{2,2})_3 = 28; for EVERY 5-tuple p of points of C^6, the space of cubics vanishing on the Veronese surface and singular at the p_i has dimension at least 1; there is an explicit 5-tuple of invertible symmetric matrices at which the space of cubics singular at the p_i has dimension exactly 26 and the Terracini span of Q_{p_i}^2·R_2 equals all of R_6; every linear combination of 5 matrices vec(A)·vec(adj A)^T has determinant 0; and some linear combination of such matrices has nonzero determinant. Checked with only the standard axioms propext, Quot.sound, Classical.choice.

**Mechanization boundary:** Formalized in Lean (standard axioms, Comparator –paranoid): the dimension counts 56, 28 and dim I(V_{2,2})_3 = 28; the universal lower bound dim L_5(V_{2,2}, 2^5) ≥ 1 for all 5-tuples; the explicit-witness facts dim L_{5,ν_3(P^5)} = 26 and Σ G_i^2 R_2 = R_6 (via explicit inverses modulo 5 of maximal minors); and the determinantal statements for the complete-conics map. Prose only: the setup identifying the projections π_E and π_F of ν_3(P^5) with G ↦ G^3 and with the map given by |I(V_{2,2})_3|, generic finiteness of both projections, Terracini's lemma, passage from the witness to general points, the derivation that Propositions 2.15 and 2.16 fail, and the analysis of the flawed rank–nullity step. Companion script only: dim L_5(V_{2,2}, 2^5) = 1 at the witness and the spanning of I(V_{2,2})_3 by the 36 cubics A_a·adj_b.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=4 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `076578bd7f24fa9a…`, `Defs.lean` `8dbcc5ea3c37681f…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/casarotti-postinghel-2301-05276-transfer
cd casarotti-postinghel-2301-05276-transfer
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms CasarottiPostinghel.counterexample_transfer_propositions'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`Certificates.lean`](Certificates.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_casarotti_postinghel_2301_05276_transfer,
  author       = {Linh V. H. Le},
  title        = {A Counterexample to the Secant-Transfer Propositions of Casarotti and Postinghel},
  year         = {2026},
  doi          = {10.5281/zenodo.25203967},
  url          = {https://doi.org/10.5281/zenodo.25203967}
}
```
