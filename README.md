# SquareBasis — Lean 4 formalization of *A Square Basis Theorem for Matroids*

[![Lean build](https://github.com/lucifer6542-gif/Basis/actions/workflows/lean.yml/badge.svg)](https://github.com/lucifer6542-gif/Basis/actions/workflows/lean.yml)

A machine-checked formalization of Youngsu Kim, *A Square Basis Theorem for Matroids*
(revised version): Theorems 1.1 and 1.2 **along the route of the paper**, and the other results
proved in the paper (Sections 2–9 and the claims of Figure 1). The list of what is not
formalized is below. Theorem and section numbers refer to the revised version; the earlier
numbering is mapped at the end of this file.

Paper: [A Square Basis Theorem for Matroids](https://lucifer6542-gif.github.io/Matroid/square-basis.html)
(DOI [10.5281/zenodo.24135969](https://doi.org/10.5281/zenodo.24135969), all versions; the revised version is
version 2, DOI [10.5281/zenodo.24943441](https://doi.org/10.5281/zenodo.24943441)).

> For every finite matroid `M` of rank at least one, the integer kernel `ker_ℤ A_M` of the
> basis incidence matrix has a `ℤ`-basis consisting of square relations
> `e_{B+i} - e_{B+j} - e_{B'+i} + e_{B'+j}`.

```lean
theorem SquareBasis.square_basis_theorem_paper {α : Type*} (M : Matroid α)
    [M.Finite] [M.RankPos] :
    ∃ S : Set (Bases M →₀ ℤ), (∀ z ∈ S, IsSquare M z) ∧
      LinearIndependent ℤ (fun z : S => (z : Bases M →₀ ℤ)) ∧
      Submodule.span ℤ S = LinearMap.ker (incidence M)
```

> **Theorem 1.2.** The basis can be chosen among the adjacent squares, those with
> `|B \ B'| = 1`.

```lean
theorem SquareBasis.adjacent_square_basis_theorem_paper {α : Type*} (M : Matroid α)
    [M.Finite] [M.RankPos] :
    ∃ S : Set (Bases M →₀ ℤ), (∀ z ∈ S, IsAdjSquare M z) ∧
      LinearIndependent ℤ (fun z : S => (z : Bases M →₀ ℤ)) ∧
      Submodule.span ℤ S = LinearMap.ker (incidence M)
```

The statements use Mathlib's own definitions of matroids (`Matroid`, `Matroid.IsBase`),
linear independence and span. The project-specific definitions (`Bases`, `incidence`,
`IsSquare`) are short and are in `SquareBasis/Defs.lean`; `IsAdjSquare` adds the condition
`(B \ B').encard = 1` and is in `SquareBasis/Adjacent.lean`.

## Status

- No `sorry`. A clean build finishes with no errors and no warnings.
- `lake env lean CheckAxioms.lean` reports, for every Lean theorem named in the table below,
  only Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`.
- `AuditAll.lean` checks every declaration in every module of `SquareBasis` and
  `TutteFormalization`, and `axiom-audit` (leanprover-community) checks every declaration under
  the `SquareBasis` namespace; neither finds an axiom outside these three.
- Two independent re-checks are run as well: `leanchecker` replays every module of the
  project in the Lean kernel, and `nanoda` (an external type checker, shipped with the pinned
  toolchain) checks every result named in the table below together with all the
  declarations it depends on, permitting only the three axioms above. Both report no errors.
- GitHub Actions rebuilds the project and reruns `CheckAxioms.lean`, `AuditAll.lean`,
  `axiom-audit`, `leanchecker` and `nanoda` on every push; the badge above shows the latest result.

## Results of the paper and their Lean names

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1 | `square_basis_theorem_paper`; with the count `N - rank A_M`: `thm11_Q` | `PaperRoute.lean`, `RankQ.lean` |
| Theorem 1.2 (Adjacent Square Basis Theorem) | `adjacent_square_basis_theorem_paper`; with the count `N - rank A_M`: `thm12_Q`; the adjacent squares generate `ker_ℤ A_M`: `span_adjSquares` | `AdjTheorem.lean`, `RankQ.lean` |
| Section 1: the four bases of an adjacent square form an induced `4`-cycle of the basis graph, and conversely | `adjSquare_cycle`, `isAdjSquare_of_cycle` | `Cycles.lean` |
| Figure 1 (`U_{2,4}`: the squares are `±z₁, ±z₂, ±z₃`, `rank ker_ℤ = 2`, `z₁ = z₂ - z₃`, any two form a `ℤ`-basis) | `figure1` | `Figure1.lean` |
| Definition 2.1 (square relations; adjacent squares) | `IsSquare`, `HasSquareBasis`; `IsAdjSquare`, `HasAdjSquareBasis` | `Defs.lean`, `Adjacent.lean` |
| Lemma 2.2 (squares = nonzero symmetric exchange binomials) | `lemma22`; binomial form `binom_square` | `Section2.lean`, `Toric.lean` |
| Proposition 2.3(a) (rank 0) | `prop23a` | `PaperRoute.lean` |
| Proposition 2.3(b) (deleting a loop) | `prop23b`, `prop23b_full` | `PaperRoute.lean`, `Section2.lean` |
| Proposition 2.3(c) (coloops) | `prop23c` | `Section2.lean` |
| Lemma 2.4 (duality) | `hasSquareBasis_dual_iff` | `Duality.lean` |
| `rank A_M`, the rank over `ℚ` (Section 1); it equals the rank of the image of `A_M` over `ℤ` | `incidenceMatrixQ`, `finrank_range_incidence_eq_rankQ`; `rank ker_ℤ A_M = N - rank A_M`: `codim_eq_Q` | `RankQ.lean` |
| `ht I_M = N - rank A_M` (Section 2, cited in the paper; proved here for rank ≥ 1) | `cor71_height_Q` (`cor71_height`, `codim_eq`) | `RankQ.lean`, `Toric.lean` |
| Proposition 3.1 (direct sums), Steps 1–5 | `prop31` (`mem_ker_iff_split`, `step3`, `tensor_basis`, `forest_basis`, `sq1`–`sq3`) | `Section3.lean`, `LinAlg.lean` |
| Lemma 4.1 | `lemma41`, `lemma41_full` | `Exact.lean` |
| Theorem 4.2 (exact sequence) | `thm42` | `Exact.lean` |
| Theorem 4.3 (lifting along a spanning tree of `H`) | `thm43` | `Section4.lean` |
| Proposition 4.4 (`H` connected ⟺ `Φ` connected) | `prop44_iff` | `Exact.lean` |
| Theorem 4.5 | `thm45` | `Section5.lean` |
| Theorem 4.6 (connected matroids) | `thm46` | `Section4.lean` |
| Lemma 5.1 | `lemma51` | `Section5.lean` |
| Lemma 5.2 | `lemma52` | `Section5.lean` |
| Proposition 5.3 (`λ = 1`, minimal counterexample) | `prop53` | `Section5.lean` |
| Remark 5.4 (Theorem 4.5 from Tutte's path theorem, second form) | `thm45_of_tutte` | `AdjTheorem.lean` |
| Tutte's theorem (cited in the paper; proved here) | `tutte_minor` | `Minor.lean` |
| Lemma 6.1(a) (loops), (b) (duality) | `lemma61a`, `hasAdjSquareBasis_dual_iff` (`IsAdjSquare.dualMap`) | `Adjacent.lean` |
| Proposition 6.2 (direct sums; spanning tree of the basis graph of `M₂`) | `adj_dsum` (`basisGraph_conn`, `tensor_family_li`, `sq1_adj`–`sq3_adj`) | `AdjDirectSum.lean` |
| Lemma 6.3 (lifting along a spanning tree of `H₁`) | `lemma63` (`H1Adj`, `adjSqAdj_of_h1Adj`, `lift_of_adjSqAdj`) | `AdjConnected.lean` |
| Lemma 6.4 (same hyperplane) | `lemma64_edge`, `lemma64` | `AdjConnected.lean` |
| Lemma 6.5 (two hyperplanes) | `lemma65` | `AdjConnected.lean` |
| The modular cut `𝒞` of the extension, and the vertices and edges of `G_{P,𝒞}` (proof of Proposition 6.7) | `extCut_modularCut`, `vertex_iff`, `edge_iff` (`edge_of_tutteAdjacent`, `tutteAdjacent_of_not_subset_union`) | `AdjConnected.lean` |
| Theorem 6.6 (Tutte's path theorem, cited in the paper; proved here, see below) | `TutteFormalization.path_theorem` | `TutteFormalization/PathTheorem.lean` |
| Proposition 6.7 (`H₁` is connected) | `prop67` | `AdjConnected.lean` |
| Proof of Theorem 1.2 (connected case, general case) | `thm12_conn`, `hasAdjSquareBasis_paper` | `AdjTheorem.lean` |
| Lemma 7.1 (unitriangularity) | `lemma61_Q` (`lemma61`) | `RankQ.lean`, `Section6.lean` |
| Proposition 7.2 (uniform matroids) | `prop62`; `rank A_{U_{k,n}} = n`: `rank_unif_Q` | `Section6.lean`, `RankQ.lean` |
| Example 7.3 (`U_{2,4}`; `r_{24} = z₁`, `r_{34} = z₂`) | `example63`, `example63_z` | `Section6.lean`, `Figure1.lean` |
| Corollary 8.1 (a) ⟺ (b) ⟺ (c) | `cor71` | `Toric.lean` |
| Corollary 8.1, existence (with adjacent squares) and minimal number of generators | `cor71_exists`, `cor81_adj`, `cor71_minimal` | `Toric.lean`, `AdjTheorem.lean` |
| Three-term Grassmann–Plücker relation (proof of Lemma 8.4) | `three_term`, `gp3` | `AdjCriterion.lean` |
| Lemma 8.4 (signs are automatic) | `lemma84` (`sign_core`, `ratio_adj`) | `AdjCriterion.lean` |
| Theorem 8.5(a), (b) (`R` a set of squares spanning `ker_ℝ A_M`) | `thm85a`, `thm85b` | `AdjCriterion.lean` |
| Uniqueness of `D` for connected `M` (after Theorem 8.5) | `thm74_unique`, `thm74b_unique` | `Theorem74.lean` |
| Corollary 8.6(a), (b) (cross ratios of adjacent squares) | `cor86a`, `cor86b`; `absCr Q z = \|cr_z(Q)\|`: `absCr_square` | `AdjCriterion.lean` |
| Degenerate adjacent squares have `\|cr_z(Q)\| = 1` (after Corollary 8.6) | `absCr_degenerate` | `AdjCriterion.lean` |
| Remark 8.7 (`U_{2,5}`: five squares of index 2; the function `χ`) | `remark75`, `remark87` | `Remark75.lean`, `Remark87.lean` |
| Proposition 9.2 (`L_□(M) = ker_ℤ A_M`), from Theorem 1.1 | `prop82` | `Section8.lean` |

Each formal proof follows the argument written in the paper, with these differences in detail:

- Where a formal statement has weaker hypotheses than the paper's (Theorem 4.3 and
  Proposition 4.4 need only that `v` is not a coloop, resp. that `M` is connected; Tutte's path
  theorem does not need `𝒞 ≠ ∅`), the paper's statement follows from it.
- Lemma 6.1(a) and Lemma 6.3 are stated in the form used in the proof of Theorem 1.2: an
  adjacent square basis of `M ＼ v` gives one of `M`. In Lemma 6.3 the spanning tree of `H₁` is
  the one chosen in the construction (`graph_basis`); the construction is that of
  Theorems 4.2 and 4.3.
- Remark 5.4 (`thm45_of_tutte`) is stated in the second form of Theorem 4.5 (for `M` with
  `M ＼ v` connected, conclusion for `Φ` of `M✶`); the first form follows with `P = M✶`.
- `rank A_M` is the rank over `ℚ` in the paper. Most files work with the rank of the image of
  the `ℤ`-linear map `incidence M`; `finrank_range_incidence_eq_rankQ` proves that it equals
  Mathlib's `Matrix.rank` of the `0/1` matrix `incidenceMatrixQ M` over `ℚ`, and the results
  whose statements involve `rank A_M` are also stated with the rank over `ℚ` (`thm11_Q`, `thm12_Q`,
  `codim_eq_Q`, `cor71_height_Q`, `lemma61_Q`; for Proposition 7.2 the rank statement is
  `rank_unif_Q`).
- Proposition 7.2: `rank A_{U_{k,n}} = n` is shown by an elementary argument (`k e_x` lies in
  the image for every `x`).
- Theorem 8.5: "`R` spans `ker_ℝ A_M`" is expressed as "some nonzero multiple of every
  `u ∈ ker_ℤ A_M` lies in the `ℤ`-span of `R`". The hypothesis that `M` is the matroid with set
  of bases `𝓑(Q) = 𝓑(Q')` is `Setup Q Q' M`. The case `k = 0` (only basis `∅`, `ε_∅ = 1`;
  no set of squares spans `ker_ℝ A_M`) is treated separately (`eps_of_isBase_empty`,
  `not_span_of_isBase_empty`). In (a), after `Q₁ = Q diag(e^x)` and Lemma 8.4, the signs `σ` and the
  matrix `G` are constructed by the argument of `thm74a` (a spanning forest, `orth_ker`, and
  the injectivity of the Plücker embedding), applied to an adjacent square basis. The
  uniqueness statement takes `M` on the ground set `[n]` and is proved directly from the
  exchange pairs `W + a`, `W + b`.
- Corollary 8.6 is stated with `absCr Q z = ∏_I |p_I(Q)|^{z_I}`, which equals `|cr_z(Q)|` for
  an adjacent square (`absCr_square`).
- Corollary 8.1: `𝒴 = K[y^{±1}]` is the group algebra `K[ℤ^𝓑]`, shown to be the localization
  of `K[y]` at `p` (`isLocalization`). The standard facts used in the proof
  (`J𝒴 ∩ K[y] = J : p^∞`, and that `𝒴 → K[ℤ^𝓑/L]` has kernel `(y^u - 1 : u ∈ L)`) are proved
  (`satP_eq_comap`, `latKer_eq_latGen`). The height `c` of `I_M 𝒴` is bounded below by a chain
  of `c + 1` prime lattice ideals (`codim_le_height`) and above by Krull's height theorem
  (Mathlib).

Tutte's path theorem (Theorem 6.6) is used through the Lean formalization
*Lean formalization of Tutte's path and homotopy theorems* (Tutte formalization contributors,
following Baker, Jin and Lorscheid), <https://github.com/mbaker386/tutte-homotopy-lean>
(commit `ab33c23`, Apache License 2.0), whose path-theorem part is included in `TutteFormalization/`
with its license.
The only changes are the Lean module syntax, explicit Mathlib imports and, in four files, the
renaming of an induction case from `h` to `ind`, as required by the pinned versions; it is built
and checked here together with the rest of the project.

Not formalized: results that the paper cites from the literature (Theorem 9.1 of Lasoń and
Michałek, Lehman's theorem in Remark 5.4, Wenzel's results on the Tutte group in Remark 9.4),
the second proof of Proposition 9.2 and Remark 8.2, which rely on Theorem 9.1, the
bibliographic Remarks 8.3 and 9.3, the remarks after Corollary 8.6 on Tutte groups and
foundations, the remark that adjacent squares are the exponent vectors of cross ratios, the
complexity estimate of Remark 9.5, and Remark 9.6, which relies on Macaulay's unmixedness
theorem and on the classification of complete intersection matroid toric ideals by
García-Marco and Ramírez Alfonsín (neither is in Mathlib).

## Versions (pinned)

| Component | Version |
|---|---|
| Lean | `leanprover/lean4:v4.37.0-rc1` (`lean-toolchain`) |
| Mathlib | commit `e62b985f6c61653ebb17cb81d85565022fb1103d` |

All dependencies are pinned (`lean-toolchain`, `lake-manifest.json`), so the project builds
with exactly these versions on any machine, independently of later changes to Lean or Mathlib.
The CI workflow is pinned as well (runner image and action versions).

## Build

```
# install elan (Lean version manager) first: https://github.com/leanprover/elan
lake exe cache get   # download prebuilt Mathlib
lake build           # must end with "Build completed successfully"
lake env lean CheckAxioms.lean
lake build TutteFormalization
lake env lean AuditAll.lean
```

## Files

| File | Content |
|---|---|
| `Defs.lean` | definitions; squares lie in `ker_ℤ A_M` |
| `Rank.lean` | integer rank, submodularity, dual rank |
| `Duality.lean` | coordinate sums, transport of square bases, Lemma 2.4 |
| `Connectivity.lean` | separators, circuit transitivity, common circuits, Tutte (set form) |
| `Minor.lean` | ranks of `M ＼ e`, `M ／ e`; connectivity of minors; Tutte's theorem |
| `Exchange.lean` | the basis-exchange condition |
| `LinAlg.lean` | bases through exact sequences, spanning trees and forests, tensor bases |
| `Lifting.lean` | the lifting step of Theorems 4.2–4.3 |
| `Section3.lean` | Proposition 3.1 |
| `Section5.lean` | Section 5 and Theorem 4.5 |
| `Section4.lean` | Theorems 4.3, 4.6 and Proposition 4.4 (`Φ ⇒ H`) |
| `Exact.lean` | Lemma 4.1, Theorem 4.2, Proposition 4.4 (both directions) |
| `PaperRoute.lean` | Proposition 2.3(a), (b) and Theorem 1.1 along the paper |
| `Section2.lean` | Lemma 2.2, Proposition 2.3(b) in full, Proposition 2.3(c) |
| `Uniform.lean` | `U_{k,n}`, the colex order, the sets `T` and `S` of Proposition 7.2 |
| `Section6.lean` | Lemma 7.1, Proposition 7.2, Example 7.3 |
| `Figure1.lean` | the claims of Figure 1 |
| `Toric.lean` | Corollary 8.1, `ht I_M = c`, binomials of squares |
| `Potential.lean` | potentials along a spanning forest |
| `Criterion.lean` | vectors orthogonal to `ker_ℤ A_M` (`orth_ker`) |
| `Plucker.lean` | Plücker coordinates, column scaling, injectivity of the Plücker embedding |
| `Theorem74.lean` | the criterion with sign conditions on a square basis (`thm74a`, `thm74b`), the uniqueness of `D` |
| `Remark75.lean` | Remark 8.7 (`U_{2,5}`, index 2) |
| `Section8.lean` | Theorem 1.1 with the count, Proposition 9.2 |
| `Adjacent.lean` | adjacent squares, Lemma 6.1 |
| `AdjDirectSum.lean` | the basis graph, Proposition 6.2 |
| `AdjConnected.lean` | the graph `H₁`, Lemmas 6.3–6.5, `G_{P,𝒞}`, Proposition 6.7 |
| `AdjTheorem.lean` | Theorem 1.2, Remark 5.4, Corollary 8.1 with adjacent squares |
| `AdjCriterion.lean` | three-term Plücker relation, Lemma 8.4, Theorem 8.5, Corollary 8.6 |
| `Remark87.lean` | Remark 8.7 (`χ`) |
| `Cycles.lean` | adjacent squares and induced `4`-cycles |
| `RankQ.lean` | `rank A_M` over `ℚ`; Theorems 1.1, 1.2, `ht I_M`, Lemma 7.1, Proposition 7.2 with it |
| `TutteFormalization/` | Tutte's path theorem (see above) |

## Numbering of the first version

The Lean names of results from the first version of the paper keep that version's numbering
(for example `prop62` is Proposition 7.2 of the revised version). The first version's
Sections 6, 7, 8 are Sections 7, 8, 9 of the revised version; Corollary 7.1 → 8.1,
Theorem 7.4 → Theorem 8.5 (the revised theorem has no sign condition, by Lemma 8.4),
Remark 7.5 → Remark 8.7, Proposition 8.2 → 9.2.

## License

Copyright 2026 Youngsu Kim.

The Lean code in this repository is released under the
[Apache License 2.0](LICENSE), the same license as Mathlib. The paper itself is released
separately under CC BY 4.0.
