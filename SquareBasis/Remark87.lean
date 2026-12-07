module

public import SquareBasis.Remark75

/-!
# Remark 8.7 of the revised paper

For `U_{2,5}`, the five squares `z_{1,2;{3},{4}}`, `z_{1,3;{2},{5}}`, `z_{1,4;{3},{5}}`,
`z_{1,5;{2},{4}}`, `z_{2,3;{4},{5}}` are linearly independent and `rank ker_ℤ = 5`, but they
generate a sublattice of index `2` (`remark75`). The function `χ : 𝓑 → ℤ/2` that is `1` on
`25, 34, 45` and `0` elsewhere satisfies the square condition for these five squares but not
for `z_{1,2;{3},{5}}`. (Elements `1, …, 5` of the paper are `0, …, 4` here.)
-/

@[expose] public section

namespace SquareBasis

open Finset

open scoped Classical in
/-- `χ = 1` on `25, 34, 45` (here `{1,4}, {2,3}, {3,4}`) and `0` elsewhere. -/
noncomputable def chi87 (X : Set (Fin 5)) : ZMod 2 :=
  if (1 ∈ X ∧ 4 ∈ X) ∨ (2 ∈ X ∧ 3 ∈ X) ∨ (3 ∈ X ∧ 4 ∈ X) then 1 else 0

/-- `u ↦ ∑_I u_I χ(I)`. -/
noncomputable def chiHom : (Bases (unif 2 5) →₀ ℤ) →ₗ[ℤ] ZMod 2 :=
  Finsupp.linearCombination ℤ (fun B : Bases (unif 2 5) => chi87 B.1)

theorem chiHom_z5 {i j b b' : Fin 5} (h1 : i ≠ b) (h2 : j ≠ b) (h3 : i ≠ b') (h4 : j ≠ b') :
    chiHom (z5 i j b b') =
      chi87 {i, b} - chi87 {j, b} - chi87 {i, b'} + chi87 {j, b'} := by
  rw [z5, e5_pair h1, e5_pair h2, e5_pair h3, e5_pair h4]
  simp [chiHom, Finsupp.linearCombination_single]

/-- **Remark 8.7.** `χ` satisfies the square condition for the five squares `zsq`, but not for
the square `z_{1,2;{3},{5}}`. -/
theorem remark87 :
    (∀ i, chiHom (zsq i) = 0) ∧ IsSquare (unif 2 5) (z5 0 1 2 4) ∧ chiHom (z5 0 1 2 4) = 1 := by
  have c0 : chiHom (zsq 0) = 0 := by
    show chiHom (z5 0 1 2 3) = 0
    rw [chiHom_z5 (by decide) (by decide) (by decide) (by decide)]
    simp [chi87]
  have c1 : chiHom (zsq 1) = 0 := by
    show chiHom (z5 0 2 1 4) = 0
    rw [chiHom_z5 (by decide) (by decide) (by decide) (by decide)]
    simp [chi87]
  have c2 : chiHom (zsq 2) = 0 := by
    show chiHom (z5 0 3 2 4) = 0
    rw [chiHom_z5 (by decide) (by decide) (by decide) (by decide)]
    simp [chi87]
    decide
  have c3 : chiHom (zsq 3) = 0 := by
    show chiHom (z5 0 4 1 3) = 0
    rw [chiHom_z5 (by decide) (by decide) (by decide) (by decide)]
    simp [chi87]
    decide
  have c4 : chiHom (zsq 4) = 0 := by
    show chiHom (z5 1 2 3 4) = 0
    rw [chiHom_z5 (by decide) (by decide) (by decide) (by decide)]
    simp [chi87]
  refine ⟨fun i => ?_, z5_isSquare (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), ?_⟩
  · fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  · rw [chiHom_z5 (by decide) (by decide) (by decide) (by decide)]
    simp [chi87]

end SquareBasis
