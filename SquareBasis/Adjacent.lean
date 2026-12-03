module

public import SquareBasis.PaperRoute

/-!
# Adjacent squares (Definition 2.1 of the revised paper, and Lemma 6.1)

A square `z_{i,j;B,B'}` is *adjacent* if `|B \ B'| = 1`. Writing `B = D + a` and `B' = D + b`,
its four bases `D+a+i, D+a+j, D+b+j, D+b+i` form a `4`-cycle in the basis graph of `M`.

* `IsAdjSquare M z` — `z` is an adjacent square.
* `HasAdjSquareBasis M` — `ker_ℤ A_M` has a `ℤ`-basis consisting of adjacent squares.
* `lemma61a` — **Lemma 6.1(a)**: if `v` is a loop, an adjacent square basis of `M ＼ v` gives
  one of `M`.
* `hasAdjSquareBasis_dual_iff` — **Lemma 6.1(b)**: the isomorphism of Lemma 2.4 maps adjacent
  squares to (negatives of) adjacent squares, so `M` has an adjacent square basis if and only
  if `M✶` does.
-/

@[expose] public section

namespace SquareBasis

open Matroid Set

universe u

variable {α : Type u}

/-- `z` is an *adjacent* square: a square `z_{i,j;B,B'}` with `|B \ B'| = 1`. -/
def IsAdjSquare (M : Matroid α) (z : Bases M →₀ ℤ) : Prop :=
  ∃ (i j : α) (B B' : Set α) (h₁ : M.IsBase (insert i B)) (h₂ : M.IsBase (insert j B))
    (h₃ : M.IsBase (insert i B')) (h₄ : M.IsBase (insert j B')),
    i ≠ j ∧ B ≠ B' ∧ i ∉ B ∧ j ∉ B ∧ i ∉ B' ∧ j ∉ B' ∧ (B \ B').encard = 1 ∧
    z = Finsupp.single ⟨_, h₁⟩ 1 - Finsupp.single ⟨_, h₂⟩ 1
        - Finsupp.single ⟨_, h₃⟩ 1 + Finsupp.single ⟨_, h₄⟩ 1

/-- `M` has an adjacent square basis: some set of adjacent squares is a `ℤ`-basis of
`ker_ℤ A_M`. -/
def HasAdjSquareBasis (M : Matroid α) : Prop :=
  ∃ S : Set (Bases M →₀ ℤ), (∀ z ∈ S, IsAdjSquare M z) ∧
    LinearIndependent ℤ (fun z : S => (z : Bases M →₀ ℤ)) ∧
    Submodule.span ℤ S = LinearMap.ker (incidence M)

theorem IsAdjSquare.isSquare {M : Matroid α} {z : Bases M →₀ ℤ} (hz : IsAdjSquare M z) :
    IsSquare M z := by
  obtain ⟨i, j, B, B', h₁, h₂, h₃, h₄, hij, hBB', hiB, hjB, hiB', hjB', -, rfl⟩ := hz
  exact ⟨i, j, B, B', h₁, h₂, h₃, h₄, hij, hBB', hiB, hjB, hiB', hjB', rfl⟩

theorem IsAdjSquare.mem_ker {M : Matroid α} {z : Bases M →₀ ℤ} (hz : IsAdjSquare M z) :
    z ∈ LinearMap.ker (incidence M) :=
  hz.isSquare.mem_ker

/-- An adjacent square basis is a square basis. -/
theorem HasAdjSquareBasis.hasSquareBasis {M : Matroid α} (h : HasAdjSquareBasis M) :
    HasSquareBasis M := by
  obtain ⟨S, hS, hli, hspan⟩ := h
  exact ⟨S, fun z hz => (hS z hz).isSquare, hli, hspan⟩

/-- If `B, B'` have the same finite size, then `|B \ B'| = |B' \ B|`. -/
theorem encard_sdiff_comm {B B' : Set α} (hB : B.Finite) (hB' : B'.Finite)
    (h : B.ncard = B'.ncard) : (B \ B').encard = (B' \ B).encard := by
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard B B' hB
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard B' B hB'
  rw [inter_comm] at h2
  have e : (B \ B').ncard = (B' \ B).ncard := by omega
  rw [← (hB.subset sdiff_subset).cast_ncard_eq, ← (hB'.subset sdiff_subset).cast_ncard_eq, e]

/-- The two `(k-1)`-sets of a square have the same size. -/
theorem ncard_eq_of_isBase_insert {M : Matroid α} {i : α} {B B' : Set α}
    (h₁ : M.IsBase (insert i B)) (h₃ : M.IsBase (insert i B')) (hiB : i ∉ B) (hiB' : i ∉ B')
    (hfin : (insert i B).Finite) (hfin' : (insert i B').Finite) : B.ncard = B'.ncard := by
  have e := h₁.ncard_eq_ncard_of_isBase h₃
  rw [Set.ncard_insert_of_notMem hiB (hfin.subset (subset_insert _ _)),
    Set.ncard_insert_of_notMem hiB' (hfin'.subset (subset_insert _ _))] at e
  omega

/-- The negative of an adjacent square is an adjacent square: `-z_{i,j;B,B'} = z_{i,j;B',B}`. -/
theorem IsAdjSquare.neg {M : Matroid α} [M.Finite] {z : Bases M →₀ ℤ} (hz : IsAdjSquare M z) :
    IsAdjSquare M (-z) := by
  obtain ⟨i, j, B, B', h₁, h₂, h₃, h₄, hij, hBB', hiB, hjB, hiB', hjB', hc, rfl⟩ := hz
  have hf : (insert i B).Finite := M.ground_finite.subset h₁.subset_ground
  have hf' : (insert i B').Finite := M.ground_finite.subset h₃.subset_ground
  have e := encard_sdiff_comm (hf.subset (subset_insert _ _)) (hf'.subset (subset_insert _ _))
    (ncard_eq_of_isBase_insert h₁ h₃ hiB hiB' hf hf')
  exact ⟨i, j, B', B, h₃, h₄, h₁, h₂, hij, hBB'.symm, hiB', hjB', hiB, hjB, e ▸ hc, by abel⟩

/-- Transport of an adjacent square basis along a linear equivalence that matches the integer
kernels and maps adjacent squares to adjacent squares. -/
theorem HasAdjSquareBasis.of_linearEquiv {β : Type*} {M : Matroid α} {M' : Matroid β}
    (φ : (Bases M →₀ ℤ) ≃ₗ[ℤ] (Bases M' →₀ ℤ))
    (hker : ∀ f, f ∈ LinearMap.ker (incidence M) ↔ φ f ∈ LinearMap.ker (incidence M'))
    (hsq : ∀ z, IsAdjSquare M z → IsAdjSquare M' (φ z)) (h : HasAdjSquareBasis M) :
    HasAdjSquareBasis M' := by
  obtain ⟨S, hS, hli, hspan⟩ := h
  refine ⟨(φ : (Bases M →₀ ℤ) →ₗ[ℤ] (Bases M' →₀ ℤ)) '' S, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hsq z (hS z hz)
  · have : LinearIndepOn ℤ id S := hli
    exact this.image (by simp [LinearEquiv.ker])
  · rw [Submodule.span_image, hspan]
    ext g
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hker f).1 hf
    · intro hg
      refine ⟨φ.symm g, (hker _).2 (by simpa using hg), by simp⟩

/-! ### Lemma 6.1(a): loops -/

/-- **Lemma 6.1(a)**, in the form used in the proof of Theorem 1.2: if `v` is a loop, an
adjacent square basis of `M ＼ v` gives one of `M`. (The proof identifies the bases, the
kernels and the adjacent squares of `M ＼ v` and `M`.) -/
theorem lemma61a (M : Matroid α) [M.Finite] {v : α} (hv : rk M {v} = 0)
    (h : HasAdjSquareBasis (M ＼ {v})) : HasAdjSquareBasis M := by
  have hvB : ∀ {B}, M.IsBase B → v ∉ B := by
    intro B hB hvB
    have := rk_indep (hB.indep.subset (singleton_subset_iff.2 hvB))
    rw [hv, ncard_singleton] at this
    norm_num at this
  have hrX : rk M (M.E \ {v}) = rk M M.E := by
    have h1 := rk_union_le M {v} (M.E \ {v})
    have h2 := rk_mono M (show M.E \ {v} ⊆ M.E from sdiff_subset)
    by_cases hvE : v ∈ M.E
    · rw [union_sdiff_cancel (singleton_subset_iff.2 hvE)] at h1
      linarith
    · rw [sdiff_singleton_eq_self hvE]
  have hbase : ∀ {B}, (M ＼ {v}).IsBase B ↔ M.IsBase B := by
    intro B
    rw [delete_isBase_iff_of_rk hrX]
    exact ⟨fun h => h.1, fun h => ⟨h, hvB h⟩⟩
  let e : Bases (M ＼ {v}) ≃ Bases M :=
    { toFun := fun B => ⟨B.1, hbase.1 B.2⟩
      invFun := fun B => ⟨B.1, hbase.2 B.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Φ : (Bases (M ＼ {v}) →₀ ℤ) ≃ₗ[ℤ] (Bases M →₀ ℤ) := Finsupp.domLCongr e
  have hinc : ∀ f, incidence M (Φ f) = incidence (M ＼ {v}) f := by
    intro f
    simp only [Φ, incidence, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain, Finsupp.linearCombination_mapDomain]
    rfl
  refine h.of_linearEquiv Φ (fun f => ?_) (fun z hz => ?_)
  · simp only [LinearMap.mem_ker, hinc]
  · obtain ⟨i, j, B, B', h₁, h₂, h₃, h₄, hij, hBB', hiB, hjB, hiB', hjB', hc, rfl⟩ := hz
    refine ⟨i, j, B, B', hbase.1 h₁, hbase.1 h₂, hbase.1 h₃, hbase.1 h₄, hij, hBB', hiB, hjB,
      hiB', hjB', hc, ?_⟩
    simp only [Φ, map_add, map_sub, Finsupp.domLCongr_single]
    rfl

/-! ### Lemma 6.1(b): duality -/

/-- `C' \ C = B \ B'` for `C = E \ (B + i + j)`, `C' = E \ (B' + i + j)`. -/
theorem compl_sdiff_compl {E B B' : Set α} {i j : α} (hB : B ⊆ E) (hiB : i ∉ B) (hjB : j ∉ B) :
    (E \ insert i (insert j B')) \ (E \ insert i (insert j B)) = B \ B' := by
  ext x
  simp only [mem_sdiff, mem_insert_iff, not_or]
  constructor
  · rintro ⟨⟨hxE, hxi, hxj, hxB'⟩, h⟩
    refine ⟨?_, hxB'⟩
    by_contra hxB
    exact h ⟨hxE, hxi, hxj, hxB⟩
  · rintro ⟨hxB, hxB'⟩
    have hxi : x ≠ i := fun h => hiB (h ▸ hxB)
    have hxj : x ≠ j := fun h => hjB (h ▸ hxB)
    exact ⟨⟨hB hxB, hxi, hxj, hxB'⟩, fun h => h.2.2.2 hxB⟩

/-- Adjacent squares of `M` are mapped to adjacent squares of `M✶` (Lemma 6.1(b)). The image
of `z_{i,j;B,B'}` is `-z_{i,j;C,C'} = z_{i,j;C',C}`, and `C' \ C = B \ B'`. -/
theorem IsAdjSquare.dualMap {M : Matroid α} {z : Bases M →₀ ℤ} (hz : IsAdjSquare M z) :
    IsAdjSquare M✶ (dualMap M z) := by
  obtain ⟨i, j, B, B', h₁, h₂, h₃, h₄, hij, hBB', hiB, hjB, hiB', hjB', hc, rfl⟩ := hz
  have hi : i ∈ M.E := h₁.subset_ground (Set.mem_insert _ _)
  have hj : j ∈ M.E := h₂.subset_ground (Set.mem_insert _ _)
  have hB : B ⊆ M.E := (Set.subset_insert _ _).trans h₁.subset_ground
  have hB' : B' ⊆ M.E := (Set.subset_insert _ _).trans h₃.subset_ground
  set C := M.E \ insert i (insert j B) with hC
  set C' := M.E \ insert i (insert j B') with hC'
  have e₁ : M.E \ insert i B = insert j C := diff_insert_eq hj hij hjB
  have e₂ : M.E \ insert j B = insert i C := by
    rw [diff_insert_eq hi hij.symm hiB, Set.insert_comm]
  have e₃ : M.E \ insert i B' = insert j C' := diff_insert_eq hj hij hjB'
  have e₄ : M.E \ insert j B' = insert i C' := by
    rw [diff_insert_eq hi hij.symm hiB', Set.insert_comm]
  have b₁ : M✶.IsBase (insert j C) := e₁ ▸ h₁.compl_isBase_dual
  have b₂ : M✶.IsBase (insert i C) := e₂ ▸ h₂.compl_isBase_dual
  have b₃ : M✶.IsBase (insert j C') := e₃ ▸ h₃.compl_isBase_dual
  have b₄ : M✶.IsBase (insert i C') := e₄ ▸ h₄.compl_isBase_dual
  have hCC' : C' ≠ C := by
    intro h
    apply hBB'
    rw [← diff_diff_insert_insert hB hi hj hiB hjB,
      ← diff_diff_insert_insert hB' hi hj hiB' hjB', ← hC, ← hC', h]
  refine ⟨i, j, C', C, b₄, b₃, b₂, b₁, hij, hCC', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hC']
  · simp [hC']
  · simp [hC]
  · simp [hC]
  · rw [hC, hC', compl_sdiff_compl hB hiB hjB, hc]
  · have c₁ : complEquiv M ⟨insert i B, h₁⟩ = ⟨insert j C, b₁⟩ := Subtype.ext e₁
    have c₂ : complEquiv M ⟨insert j B, h₂⟩ = ⟨insert i C, b₂⟩ := Subtype.ext e₂
    have c₃ : complEquiv M ⟨insert i B', h₃⟩ = ⟨insert j C', b₃⟩ := Subtype.ext e₃
    have c₄ : complEquiv M ⟨insert j B', h₄⟩ = ⟨insert i C', b₄⟩ := Subtype.ext e₄
    simp only [SquareBasis.dualMap, map_add, map_sub, Finsupp.domLCongr_single, c₁, c₂, c₃, c₄]
    abel

/-- **Lemma 6.1(b) (duality).** If `1 ≤ rank M ≤ |E| - 1`, then `M` has an adjacent square
basis if and only if `M✶` does. -/
theorem hasAdjSquareBasis_dual_iff (M : Matroid α) [M.Finite] [M.RankPos] [M✶.RankPos] :
    HasAdjSquareBasis M✶ ↔ HasAdjSquareBasis M := by
  constructor
  · intro h
    have : M✶.Finite := ⟨by simpa using M.ground_finite⟩
    have : M✶✶.RankPos := by rw [dual_dual]; infer_instance
    have h' := h.of_linearEquiv (dualMap M✶) (mem_ker_iff_dualMap M✶)
      (fun z hz => hz.dualMap)
    rwa [dual_dual] at h'
  · exact HasAdjSquareBasis.of_linearEquiv (dualMap M) (mem_ker_iff_dualMap M)
      (fun z hz => hz.dualMap)

/-- If the whole ground set is a base, then `ker_ℤ A_M = 0`, and the empty set is an adjacent
square basis. -/
theorem hasAdjSquareBasis_of_isBase_ground (M : Matroid α) [M.Finite] [M.RankPos]
    (hE : M.IsBase M.E) : HasAdjSquareBasis M := by
  classical
  have hsub : ∀ B : Bases M, B = ⟨M.E, hE⟩ := by
    intro B
    apply Subtype.ext
    exact Set.eq_of_subset_of_ncard_le B.2.subset_ground
      (le_of_eq (hE.ncard_eq_ncard_of_isBase B.2)) M.ground_finite
  obtain ⟨x, hx⟩ : M.E.Nonempty := by
    rcases M.E.eq_empty_or_nonempty with h | h
    · exact absurd (h ▸ hE) M.empty_not_isBase
    · exact h
  refine ⟨∅, by simp, linearIndependent_empty_type, ?_⟩
  rw [Submodule.span_empty]
  symm
  rw [eq_bot_iff]
  intro f hf
  have hf1 : f = Finsupp.single ⟨M.E, hE⟩ (f ⟨M.E, hE⟩) := by
    ext B; rw [hsub B]; simp
  rw [LinearMap.mem_ker, hf1] at hf
  have := congrFun hf x
  simp only [incidence, Finsupp.linearCombination_single, Pi.smul_apply,
    Set.indicator_of_mem hx, smul_eq_mul, mul_one, Pi.zero_apply] at this
  rw [Submodule.mem_bot, hf1, this, Finsupp.single_zero]

end SquareBasis
