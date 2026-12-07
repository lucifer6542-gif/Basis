module

public import SquareBasis.Adjacent

/-!
# Proposition 6.2 of the revised paper: direct sums preserve adjacent square bases

We use the notation and the proof of Proposition 3.1 (`prop31`), with one change in Step 4:
the `ℤ`-basis `{e_I - e_{I₂⁰}}` of `V₂⁰` is replaced by the edge vectors `e_I - e_{I'}` of a
spanning tree `𝒯₂` of the basis graph of `M₂` (`basisGraph_conn`, `graph_basis`). Families
(1) and (2) consist of adjacent squares because `(D ⊔ I) \ (D' ⊔ I) = D \ D'`, and the new
family (3') `u_{ab} ⊗ (e_I - e_{I'})` consists of adjacent squares because `|I \ I'| = 1`.
-/

@[expose] public section

namespace SquareBasis

open Matroid Set

universe u

variable {α : Type u}

/-! ### The basis graph -/

/-- The basis graph of `N`: `I — I'` if `|I' \ I| = 1`. -/
def BAdj (N : Matroid α) (I I' : Bases N) : Prop := (I'.1 \ I.1).encard = 1

/-- The basis graph is connected (basis exchange). -/
theorem basisGraph_conn (N : Matroid α) [N.Finite] (r B : Bases N) :
    Relation.ReflTransGen (BAdj N) r B := by
  classical
  have main : ∀ n, ∀ B : Bases N, (B.1 \ r.1).ncard = n →
      Relation.ReflTransGen (BAdj N) r B := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro B hn
    by_cases hBr : B = r
    · rw [hBr]
    have hBr' : ¬ B.1 ⊆ r.1 := by
      intro hsub
      exact hBr (Subtype.ext (B.2.eq_of_subset_isBase r.2 hsub))
    obtain ⟨e, heB, her⟩ := not_subset.1 hBr'
    obtain ⟨y, ⟨hyr, hyB⟩, hB'⟩ := B.2.exchange r.2 ⟨heB, her⟩
    let B' : Bases N := ⟨_, hB'⟩
    have hfin : (B.1 \ r.1).Finite :=
      N.ground_finite.subset (sdiff_subset.trans B.2.subset_ground)
    have hlt : (B'.1 \ r.1).ncard < n := by
      rw [← hn]
      apply Set.ncard_lt_ncard _ hfin
      refine ⟨?_, fun h => ?_⟩
      · rintro x ⟨hx, hxr⟩
        rcases hx with rfl | ⟨hxB, -⟩
        · exact absurd hyr hxr
        · exact ⟨hxB, hxr⟩
      · have := h ⟨heB, her⟩
        rcases this.1 with h' | h'
        · rw [h'] at her; exact her hyr
        · exact h'.2 rfl
    refine (ih _ hlt B' rfl).tail ?_
    show (B.1 \ insert y (B.1 \ {e})).encard = 1
    have he : B.1 \ insert y (B.1 \ {e}) = {e} := by
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or, not_and, not_not]
      constructor
      · rintro ⟨hx, -, h⟩
        exact h hx
      · intro hx
        subst hx
        exact ⟨heB, fun h => hyB (h ▸ heB), fun _ => rfl⟩
    rw [he, encard_singleton]
  exact main _ B rfl

/-! ### Linear algebra -/

section Tensor

variable {P Q κ : Type*}

/-- The row of `f` at `p`. -/
noncomputable def rowAt (p : P) : (P × Q →₀ ℤ) →ₗ[ℤ] (Q →₀ ℤ) :=
  Finsupp.lcomapDomain (fun q => (p, q)) (fun _ _ h => (Prod.ext_iff.1 h).2)

theorem rowAt_apply (p : P) (f : P × Q →₀ ℤ) (q : Q) : rowAt p f q = f (p, q) := rfl

theorem rowAt_single [DecidableEq P] (p p' : P) (q : Q) (c : ℤ) :
    rowAt p (Finsupp.single (p', q) c) = if p' = p then Finsupp.single q c else 0 := by
  classical
  ext q'
  rw [rowAt_apply]
  by_cases h : p' = p
  · subst h
    simp only [ite_true, Finsupp.single_apply, Prod.mk.injEq, true_and]
  · simp only [h, ite_false, Finsupp.single_apply, Prod.mk.injEq, false_and, Finsupp.coe_zero,
      Pi.zero_apply]

/-- If `y` is linearly independent, so is `(q, a) ↦ y_a ⊗ e_q`. -/
theorem tensor_family_li (y : κ → (P →₀ ℤ)) (hy : LinearIndependent ℤ y) :
    LinearIndependent ℤ (fun qa : Q × κ => (emb qa.1 (y qa.2) : P × Q →₀ ℤ)) := by
  classical
  rw [linearIndependent_iff']
  intro t c hc i hi
  have h1 := congrArg (col i.1) hc
  rw [map_sum, map_zero] at h1
  simp only [map_zsmul, col_emb] at h1
  rw [← Finset.sum_filter_add_sum_filter_not t (fun j => j.1 = i.1)] at h1
  rw [Finset.sum_eq_zero (s := t.filter (fun j => ¬ j.1 = i.1)) (fun j hj => by
    rw [ite_eq_right (Finset.mem_filter.1 hj).2, smul_zero]), add_zero] at h1
  rw [Finset.sum_congr rfl (fun j hj => by rw [ite_eq_left (Finset.mem_filter.1 hj).2])] at h1
  have hinj : Set.InjOn (fun j : Q × κ => j.2) (t.filter (fun j => j.1 = i.1)) := by
    intro j hj j' hj' h
    exact Prod.ext ((Finset.mem_filter.1 hj).2.trans (Finset.mem_filter.1 hj').2.symm) h
  have h2 : ∑ w ∈ (t.filter (fun j => j.1 = i.1)).image (fun j => j.2),
      c (i.1, w) • y w = 0 := by
    rw [Finset.sum_image hinj, ← h1]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j = (i.1, j.2) := Prod.ext (Finset.mem_filter.1 hj).2 rfl
    rw [← hj']
  exact linearIndependent_iff'.1 hy _ (fun w => c (i.1, w)) h2 i.2
    (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩, rfl⟩)

end Tensor

/-! ### Proposition 6.2 -/

section Prop62

variable {M : Matroid α} [M.Finite] {X : Set α}

theorem sq1_adj (hX : Sep M X) (q : Bases (M ↾ (M.E \ X))) {w : Bases (M ↾ X) →₀ ℤ}
    (hw : IsAdjSquare (M ↾ X) w) : IsAdjSquare M ((splitEquiv M X hX).symm (emb q w)) := by
  classical
  obtain ⟨i, j, D, D', h₁, h₂, h₃, h₄, hij, hDD', hiD, hjD, hiD', hjD', hc, rfl⟩ := hw
  have hq : q.1 ⊆ M.E \ X := q.2.subset_ground
  have hDX : ∀ {i : α} {D : Set α}, (M ↾ X).IsBase (insert i D) → insert i D ⊆ X :=
    fun h => h.subset_ground
  have b₁ := isBase_union hX h₁ q.2
  have b₂ := isBase_union hX h₂ q.2
  have b₃ := isBase_union hX h₃ q.2
  have b₄ := isBase_union hX h₄ q.2
  rw [insert_union] at b₁ b₂ b₃ b₄
  have hnot : ∀ {x : α}, x ∈ X → x ∉ q.1 := fun hx h => (hq h).2 hx
  refine ⟨i, j, D ∪ q.1, D' ∪ q.1, b₁, b₂, b₃, b₄, hij, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hDD'
    have e : ∀ {E : Set α}, E ⊆ X → (E ∪ q.1) ∩ X = E := by
      intro E hE
      ext x; simp only [mem_inter_iff, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd hx (hq h).2
      · intro h; exact ⟨Or.inl h, hE h⟩
    rw [← e ((subset_insert i D).trans (hDX h₁)), ← e ((subset_insert i D').trans (hDX h₃)), h]
  · rintro (h | h)
    · exact hiD h
    · exact hnot (hDX h₁ (mem_insert _ _)) h
  · rintro (h | h)
    · exact hjD h
    · exact hnot (hDX h₂ (mem_insert _ _)) h
  · rintro (h | h)
    · exact hiD' h
    · exact hnot (hDX h₃ (mem_insert _ _)) h
  · rintro (h | h)
    · exact hjD' h
    · exact hnot (hDX h₄ (mem_insert _ _)) h
  · have e : (D ∪ q.1) \ (D' ∪ q.1) = D \ D' := by
      ext x; simp only [mem_sdiff, mem_union, not_or]
      constructor
      · rintro ⟨h | h, hxD', hxq⟩
        · exact ⟨h, hxD'⟩
        · exact absurd h hxq
      · rintro ⟨h, hxD'⟩
        exact ⟨Or.inl h, hxD', hnot ((subset_insert i D).trans (hDX h₁) h)⟩
    rw [e, hc]
  · simp only [emb, map_add, map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      splitEquiv_symm_single]
    have e1 : (basesEquiv M X hX).symm (⟨insert i D, h₁⟩, q) = ⟨insert i (D ∪ q.1), b₁⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, insert_union])
    have e2 : (basesEquiv M X hX).symm (⟨insert j D, h₂⟩, q) = ⟨insert j (D ∪ q.1), b₂⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, insert_union])
    have e3 : (basesEquiv M X hX).symm (⟨insert i D', h₃⟩, q) = ⟨insert i (D' ∪ q.1), b₃⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, insert_union])
    have e4 : (basesEquiv M X hX).symm (⟨insert j D', h₄⟩, q) = ⟨insert j (D' ∪ q.1), b₄⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, insert_union])
    rw [e1, e2, e3, e4]


theorem sq2_adj (hX : Sep M X) (p : Bases (M ↾ X)) {w : Bases (M ↾ (M.E \ X)) →₀ ℤ}
    (hw : IsAdjSquare (M ↾ (M.E \ X)) w) : IsAdjSquare M ((splitEquiv M X hX).symm (embL p w)) := by
  classical
  obtain ⟨i, j, D, D', h₁, h₂, h₃, h₄, hij, hDD', hiD, hjD, hiD', hjD', hc, rfl⟩ := hw
  have hp : p.1 ⊆ X := p.2.subset_ground
  have hDX : ∀ {i : α} {D : Set α}, (M ↾ (M.E \ X)).IsBase (insert i D) →
      insert i D ⊆ M.E \ X := fun h => h.subset_ground
  have b₁ := isBase_union hX p.2 h₁
  have b₂ := isBase_union hX p.2 h₂
  have b₃ := isBase_union hX p.2 h₃
  have b₄ := isBase_union hX p.2 h₄
  rw [union_insert] at b₁ b₂ b₃ b₄
  have hnot : ∀ {x : α}, x ∈ M.E \ X → x ∉ p.1 := fun hx h => hx.2 (hp h)
  refine ⟨i, j, p.1 ∪ D, p.1 ∪ D', b₁, b₂, b₃, b₄, hij, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hDD'
    have e : ∀ {E : Set α}, E ⊆ M.E \ X → (p.1 ∪ E) \ X = E := by
      intro E hE
      ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd (hp h) hx
        · exact h
      · intro h; exact ⟨Or.inr h, (hE h).2⟩
    rw [← e ((subset_insert i D).trans (hDX h₁)), ← e ((subset_insert i D').trans (hDX h₃)), h]
  · rintro (h | h)
    · exact hnot (hDX h₁ (mem_insert _ _)) h
    · exact hiD h
  · rintro (h | h)
    · exact hnot (hDX h₂ (mem_insert _ _)) h
    · exact hjD h
  · rintro (h | h)
    · exact hnot (hDX h₃ (mem_insert _ _)) h
    · exact hiD' h
  · rintro (h | h)
    · exact hnot (hDX h₄ (mem_insert _ _)) h
    · exact hjD' h
  · have e : (p.1 ∪ D) \ (p.1 ∪ D') = D \ D' := by
      ext x; simp only [mem_sdiff, mem_union, not_or]
      constructor
      · rintro ⟨h | h, hxp, hxD'⟩
        · exact absurd h hxp
        · exact ⟨h, hxD'⟩
      · rintro ⟨h, hxD'⟩
        exact ⟨Or.inr h, hnot ((subset_insert i D).trans (hDX h₁) h), hxD'⟩
    rw [e, hc]
  · simp only [embL, map_add, map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      splitEquiv_symm_single]
    have e1 : (basesEquiv M X hX).symm (p, ⟨insert i D, h₁⟩) = ⟨insert i (p.1 ∪ D), b₁⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, union_insert])
    have e2 : (basesEquiv M X hX).symm (p, ⟨insert j D, h₂⟩) = ⟨insert j (p.1 ∪ D), b₂⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, union_insert])
    have e3 : (basesEquiv M X hX).symm (p, ⟨insert i D', h₃⟩) = ⟨insert i (p.1 ∪ D'), b₃⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, union_insert])
    have e4 : (basesEquiv M X hX).symm (p, ⟨insert j D', h₄⟩) = ⟨insert j (p.1 ∪ D'), b₄⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, union_insert])
    rw [e1, e2, e3, e4]


theorem sq3_adj (hX : Sep M X) {q q₀ : Bases (M ↾ (M.E \ X))} (hq : q ≠ q₀) (hqq : (q.1 \ q₀.1).encard = 1) {a b : α} {D : Set α}
    (h₁ : (M ↾ X).IsBase (insert a D)) (h₂ : (M ↾ X).IsBase (insert b D)) (hab : a ≠ b)
    (haD : a ∉ D) (hbD : b ∉ D) :
    IsAdjSquare M ((splitEquiv M X hX).symm
      (emb q (Finsupp.single ⟨_, h₁⟩ 1 - Finsupp.single ⟨_, h₂⟩ 1) -
        emb q₀ (Finsupp.single ⟨_, h₁⟩ 1 - Finsupp.single ⟨_, h₂⟩ 1))) := by
  classical
  have hqE : q.1 ⊆ M.E \ X := q.2.subset_ground
  have hq₀E : q₀.1 ⊆ M.E \ X := q₀.2.subset_ground
  have hDX : insert a D ⊆ X := h₁.subset_ground
  have hbX : b ∈ X := h₂.subset_ground (mem_insert _ _)
  have b₁ := isBase_union hX h₁ q.2
  have b₂ := isBase_union hX h₂ q.2
  have b₃ := isBase_union hX h₁ q₀.2
  have b₄ := isBase_union hX h₂ q₀.2
  rw [insert_union] at b₁ b₂ b₃ b₄
  refine ⟨a, b, D ∪ q.1, D ∪ q₀.1, b₁, b₂, b₃, b₄, hab, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hq
    have e : ∀ {E : Set α}, E ⊆ M.E \ X → (D ∪ E) \ X = E := by
      intro E hE
      ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd (hDX (mem_insert_of_mem _ h)) hx
        · exact h
      · intro h; exact ⟨Or.inr h, (hE h).2⟩
    apply Subtype.ext
    rw [← e hqE, ← e hq₀E, h]
  · rintro (h | h)
    · exact haD h
    · exact (hqE h).2 (hDX (mem_insert _ _))
  · rintro (h | h)
    · exact hbD h
    · exact (hqE h).2 hbX
  · rintro (h | h)
    · exact haD h
    · exact (hq₀E h).2 (hDX (mem_insert _ _))
  · rintro (h | h)
    · exact hbD h
    · exact (hq₀E h).2 hbX
  · have e : (D ∪ q.1) \ (D ∪ q₀.1) = q.1 \ q₀.1 := by
      ext x; simp only [mem_sdiff, mem_union, not_or]
      constructor
      · rintro ⟨h | h, hxD, hxq₀⟩
        · exact absurd h hxD
        · exact ⟨h, hxq₀⟩
      · rintro ⟨h, hxq₀⟩
        exact ⟨Or.inr h, fun hxD => (hqE h).2 (hDX (mem_insert_of_mem _ hxD)), hxq₀⟩
    rw [e, hqq]
  · simp only [emb, map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      splitEquiv_symm_single]
    have e1 : (basesEquiv M X hX).symm (⟨insert a D, h₁⟩, q) = ⟨insert a (D ∪ q.1), b₁⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, insert_union])
    have e2 : (basesEquiv M X hX).symm (⟨insert b D, h₂⟩, q) = ⟨insert b (D ∪ q.1), b₂⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, insert_union])
    have e3 : (basesEquiv M X hX).symm (⟨insert a D, h₁⟩, q₀) = ⟨insert a (D ∪ q₀.1), b₃⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, insert_union])
    have e4 : (basesEquiv M X hX).symm (⟨insert b D, h₂⟩, q₀) = ⟨insert b (D ∪ q₀.1), b₄⟩ :=
      Subtype.ext (by rw [basesEquiv_symm_val, insert_union])
    rw [e1, e2, e3, e4]
    abel


/-- **Proposition 6.2.** If `X` is a separator of `M`, both parts have rank at least one and
`M | X`, `M | (E - X)` have adjacent square bases, then `M` has an adjacent square basis: the
families (1) `w ⊗ e_I`, (2) `e_{I₁⁰} ⊗ s` and (3') `u_{ab} ⊗ (e_I - e_{I'})` for the edges
`{I, I'}` of a spanning tree of the basis graph of `M | (E - X)`. -/
theorem adj_dsum (hX : Sep M X) [(M ↾ X).RankPos] [(M ↾ (M.E \ X)).RankPos]
    (h1 : HasAdjSquareBasis (M ↾ X)) (h2 : HasAdjSquareBasis (M ↾ (M.E \ X))) :
    HasAdjSquareBasis M := by
  classical
  have hXE : X ⊆ M.E := hX.1
  have : (M ↾ X).Finite := restrict_finite (M.ground_finite.subset hXE)
  have : (M ↾ (M.E \ X)).Finite := restrict_finite (M.ground_finite.subset sdiff_subset)
  obtain ⟨R₁, hR₁sq, hR₁li, hR₁span⟩ := h1
  obtain ⟨R₂, hR₂sq, hR₂li, hR₂span⟩ := h2
  obtain ⟨J₁, hJ₁⟩ := (M ↾ X).exists_isBase
  obtain ⟨J₂, hJ₂⟩ := (M ↾ (M.E \ X)).exists_isBase
  set I₁ : Bases (M ↾ X) := ⟨J₁, hJ₁⟩ with hI₁
  set I₂ : Bases (M ↾ (M.E \ X)) := ⟨J₂, hJ₂⟩ with hI₂
  set Ψ := splitEquiv M X hX with hΨ
  set A₁ := incidence (M ↾ X) with hA₁
  set K₁ := LinearMap.ker A₁ with hK₁
  set K₂ := LinearMap.ker (incidence (M ↾ (M.E \ X))) with hK₂
  set L0 : Submodule ℤ (Bases (M ↾ X) × Bases (M ↾ (M.E \ X)) →₀ ℤ) :=
    (LinearMap.ker (incidence M)).comap (Ψ.symm : _ →ₗ[ℤ] _) with hL0def
  have hL0 : ∀ f, f ∈ L0 ↔ Finsupp.mapDomain Prod.fst f ∈ K₁ ∧
      Finsupp.mapDomain Prod.snd f ∈ K₂ := fun f => by
    simp only [hL0def, Submodule.mem_comap, LinearEquiv.coe_coe]
    exact mem_ker_iff_split hX f
  set ρ := colInc (Q := Bases (M ↾ (M.E \ X))) A₁ with hρ
  -- family (1): a basis of `L0 ∩ ker ρ = K₁ ⊗ V₂`
  obtain ⟨hS₁li, hS₁span⟩ := tensor_basis (Q := Bases (M ↾ (M.E \ X))) K₁ R₁ hR₁li hR₁span
  set S₁ := ⋃ q : Bases (M ↾ (M.E \ X)), (emb q : (Bases (M ↾ X) →₀ ℤ) → _) '' R₁ with hS₁
  have hker : Submodule.span ℤ S₁ = L0 ⊓ LinearMap.ker ρ := by
    rw [hS₁span]
    apply le_antisymm
    · intro f hf
      simp only [Submodule.mem_iInf, Submodule.mem_comap, hK₁, LinearMap.mem_ker] at hf
      have hρf : ρ f = 0 := by
        ext q a
        rw [hρ, colInc_apply, hf q]
        rfl
      refine ⟨(hL0 f).2 ⟨?_, ?_⟩, hρf⟩
      · rw [hK₁, LinearMap.mem_ker, ← sum_colInc, ← hρ, hρf, map_zero]
      · have : Finsupp.mapDomain Prod.snd f = 0 := by
          ext q
          rw [mapDomain_snd_apply]
          exact total_eq_zero_of_mem_ker (M ↾ X) (LinearMap.mem_ker.2 (hf q))
        rw [this]; exact K₂.zero_mem
    · rintro f ⟨-, hf⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker] at hf
      simp only [Submodule.mem_iInf, Submodule.mem_comap, hK₁, LinearMap.mem_ker]
      intro q
      rw [← colInc_apply, ← hρ, hf]
      rfl
  -- Step 3 data for `M₁`
  obtain ⟨ι, φ, u, hφli, hφu, hushape, hΛ⟩ := step3 (M ↾ X)
  -- a spanning tree `𝒯₂` of the basis graph of `M₂`, rooted at `I₂⁰`
  obtain ⟨par, hpar, hparli, hparspan⟩ := graph_basis I₂ (BAdj (M ↾ (M.E \ X)))
    (fun B => basisGraph_conn _ I₂ B)
  have hparne : ∀ a : {q : Bases (M ↾ (M.E \ X)) // q ≠ I₂}, a.1 ≠ par a := by
    intro a h
    have := hpar a
    rw [BAdj, ← h, sdiff_self, encard_empty] at this
    exact zero_ne_one this
  set y : {q : Bases (M ↾ (M.E \ X)) // q ≠ I₂} → (Bases (M ↾ (M.E \ X)) →₀ ℤ) :=
    fun a => Finsupp.single a.1 1 - Finsupp.single (par a) 1 with hy
  set x₁ : α → ℤ := A₁ (Finsupp.single I₁ 1) with hx₁
  -- the coordinate sum over `X`
  have hXfin : X.Finite := M.ground_finite.subset hXE
  let σE : (α → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x => ∑ a ∈ hXfin.toFinset, x a
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum] }
  have hσE : ∀ J : Bases (M ↾ X), σE (A₁ (Finsupp.single J 1)) = J₁.ncard := by
    intro J
    show ∑ a ∈ hXfin.toFinset, A₁ (Finsupp.single J 1) a = _
    simp only [hA₁, incidence, Finsupp.linearCombination_single, one_smul, Set.indicator_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : ((hXfin.toFinset.filter (· ∈ J.1) : Finset α) : Set α) = J.1 := by
      ext x
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨J.2.subset_ground h, h⟩⟩
    have h2 := Set.ncard_coe_finset (hXfin.toFinset.filter (· ∈ J.1))
    rw [h1] at h2
    rw [← h2, J.2.ncard_eq_ncard_of_isBase hJ₁]
  have hk₁ : (J₁.ncard : ℤ) ≠ 0 := by
    have := (Set.ncard_pos (hXfin.subset hJ₁.subset_ground)).2 hJ₁.nonempty
    omega
  have hσφ : ∀ i, σE (φ i) = 0 := by
    intro i
    obtain ⟨a, b, D, h₁, h₂, -, -, -, hu⟩ := hushape i
    rw [← hφu i, hu, map_sub, map_sub, hσE, hσE, sub_self]
  -- the map `s ↦ ρ(e_{I₁⁰} ⊗ s)`
  let μ : (Bases (M ↾ (M.E \ X)) →₀ ℤ) →ₗ[ℤ] (Bases (M ↾ (M.E \ X)) →₀ (α → ℤ)) :=
    Finsupp.mapRange.linearMap (LinearMap.smulRight LinearMap.id x₁)
  have hμ : ∀ g q, μ g q = g q • x₁ := fun g q => rfl
  have hρL : ∀ g, ρ (embL I₁ g) = μ g := by
    intro g
    have : ρ ∘ₗ embL I₁ = μ := by
      apply Finsupp.lhom_ext
      intro q c
      simp only [LinearMap.coe_comp, Function.comp_apply, embL, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, hρ, colInc, Finsupp.linearCombination_single]
      ext q' a
      by_cases h : q = q'
      · subst h; simp [μ, hx₁]
      · simp [μ, h]
    exact LinearMap.congr_fun this g
  have hρemb : ∀ q w, ρ (emb q w) = Finsupp.single q (A₁ w) := by
    intro q w
    have : ρ ∘ₗ emb q = (Finsupp.lsingle q) ∘ₗ A₁ := by
      apply Finsupp.lhom_ext
      intro p c
      simp only [LinearMap.coe_comp, Function.comp_apply, emb, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, hρ, colInc, Finsupp.linearCombination_single,
        Finsupp.lsingle_apply, Finsupp.smul_single]
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact LinearMap.congr_fun this w
  -- the family `t`: (2) and (3)
  let t : R₂ ⊕ (ι × {q : Bases (M ↾ (M.E \ X)) // q ≠ I₂}) →
      (Bases (M ↾ X) × Bases (M ↾ (M.E \ X)) →₀ ℤ) :=
    Sum.elim (fun s => embL I₁ s.1) (fun iq => emb iq.2.1 (u iq.1) - emb (par iq.2) (u iq.1))
  let vA : R₂ → (Bases (M ↾ (M.E \ X)) →₀ (α → ℤ)) := fun s => μ s.1
  let vB : ι × {q : Bases (M ↾ (M.E \ X)) // q ≠ I₂} → (Bases (M ↾ (M.E \ X)) →₀ (α → ℤ)) :=
    fun iq => Finsupp.single iq.2.1 (φ iq.1) - Finsupp.single (par iq.2) (φ iq.1)
  have hρt : ρ ∘ t = Sum.elim vA vB := by
    funext i
    rcases i with s | ⟨i, q⟩
    · simp only [Function.comp_apply, Sum.elim_inl, t, vA, hρL]
    · simp only [Function.comp_apply, Sum.elim_inr, t, vB, map_sub, hρemb]
      rw [hA₁, hφu]
  -- squares
  have htsq : ∀ i, IsAdjSquare M (Ψ.symm (t i)) := by
    intro i
    rcases i with s | ⟨i, q⟩
    · exact sq2_adj hX I₁ (hR₂sq s.1 s.2)
    · obtain ⟨a, b, D, h₁, h₂, hab, haD, hbD, hu⟩ := hushape i
      show IsAdjSquare M (Ψ.symm (emb q.1 (u i) - emb (par q) (u i)))
      rw [hu]
      exact sq3_adj hX (hparne q) (hpar q) h₁ h₂ hab haD hbD
  have ht : ∀ i, t i ∈ L0 := by
    intro i
    simp only [hL0def, Submodule.mem_comap, LinearEquiv.coe_coe]
    exact (htsq i).mem_ker
  -- independence of `ρ ∘ t`
  obtain ⟨a₀, ha₀⟩ := hJ₁.nonempty
  have hx₁a₀ : x₁ a₀ = 1 := by
    show A₁ (Finsupp.single I₁ 1) a₀ = 1
    rw [hA₁, hI₁]
    simp [incidence, Finsupp.linearCombination_single, Set.indicator_of_mem ha₀]
  have hμker : LinearMap.ker μ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    ext q
    have := congrArg (fun F => F q a₀) hg
    simp only [hμ, Pi.smul_apply, hx₁a₀, smul_eq_mul, mul_one, Finsupp.coe_zero,
      Pi.zero_apply] at this
    simpa using this
  have hA : LinearIndependent ℤ vA := hR₂li.map' μ hμker
  have hB : LinearIndependent ℤ vB := by
    -- `vB (i, a) = Θ ((e_a - e_{par a}) ⊗ e_i)`, and `Θ` is injective since `φ` is independent
    have h1 : LinearIndependent ℤ (fun iq : ι × {q : Bases (M ↾ (M.E \ X)) // q ≠ I₂} =>
        (emb iq.1 (y iq.2) : Bases (M ↾ (M.E \ X)) × ι →₀ ℤ)) := tensor_family_li y hparli
    let Θ : (Bases (M ↾ (M.E \ X)) × ι →₀ ℤ) →ₗ[ℤ] (Bases (M ↾ (M.E \ X)) →₀ (α → ℤ)) :=
      Finsupp.linearCombination ℤ
        (fun qi : Bases (M ↾ (M.E \ X)) × ι => Finsupp.single qi.1 (φ qi.2))
    have hΘ : LinearMap.ker Θ = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro f hf
      ext ⟨q, i⟩
      have hc : ∀ g : Bases (M ↾ (M.E \ X)) × ι →₀ ℤ,
          Θ g q = Finsupp.linearCombination ℤ φ (rowAt q g) := by
        intro g
        induction g using Finsupp.induction_linear with
        | zero => simp
        | add g₁ g₂ h₁ h₂ => rw [map_add, Finsupp.add_apply, h₁, h₂, map_add, map_add]
        | single qi c =>
          obtain ⟨q', i'⟩ := qi
          rw [rowAt_single]
          by_cases h : q' = q
          · subst h; simp [Θ, Finsupp.linearCombination_single]
          · simp [Θ, Finsupp.linearCombination_single, h]
      have h0 := hc f
      rw [hf, Finsupp.coe_zero, Pi.zero_apply] at h0
      have := linearIndependent_iff.1 hφli _ h0.symm
      have := congrArg (fun r => r i) this
      simpa [rowAt_apply] using this
    have h2 : vB = Θ ∘ (fun iq : ι × {q : Bases (M ↾ (M.E \ X)) // q ≠ I₂} =>
        (emb iq.1 (y iq.2) : Bases (M ↾ (M.E \ X)) × ι →₀ ℤ)) := by
      funext iq
      simp [vB, Θ, y, emb]
    rw [h2]
    exact h1.map' Θ hΘ
  -- `e_q ⊗ w - e_{I₂⁰} ⊗ w` lies in the span of `vB` for `w ∈ span φ`
  have hLq : ∀ (q : Bases (M ↾ (M.E \ X))) (w : α → ℤ), w ∈ Submodule.span ℤ (range φ) →
      Finsupp.single q w - Finsupp.single I₂ w ∈ Submodule.span ℤ (range vB) := by
    intro q w hw
    let Lq : (α → ℤ) →ₗ[ℤ] (Bases (M ↾ (M.E \ X)) →₀ (α → ℤ)) :=
      Finsupp.lsingle q - Finsupp.lsingle I₂
    suffices hs : ∀ i, Lq (φ i) ∈ Submodule.span ℤ (range vB) by
      have : Submodule.span ℤ (range φ) ≤ (Submodule.span ℤ (range vB)).comap Lq := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hs i
      exact this hw
    intro i
    let T : (Bases (M ↾ (M.E \ X)) →₀ ℤ) →ₗ[ℤ] (Bases (M ↾ (M.E \ X)) →₀ (α → ℤ)) :=
      Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton ℤ (α → ℤ) (φ i))
    have hT : ∀ a b : Bases (M ↾ (M.E \ X)), T (Finsupp.single a 1 - Finsupp.single b 1) =
        Finsupp.single a (φ i) - Finsupp.single b (φ i) := by
      intro a b
      rw [map_sub]
      simp [T]
    have hmem : Finsupp.single q (1 : ℤ) - Finsupp.single I₂ 1 ∈ Submodule.span ℤ (range y) := by
      rw [hy, hparspan, LinearMap.mem_ker]
      simp
    have h1 : T (Finsupp.single q 1 - Finsupp.single I₂ 1) ∈ Submodule.span ℤ (T '' range y) := by
      rw [Submodule.span_image]
      exact Submodule.mem_map_of_mem hmem
    have h2 : T '' range y ⊆ range vB := by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨(i, a), by simp only [vB, hy, hT]⟩
    have h3 : Lq (φ i) = T (Finsupp.single q 1 - Finsupp.single I₂ 1) := by
      rw [hT]
      simp [Lq]
    rw [h3]
    exact Submodule.span_mono h2 h1
  let Φ0 : (Bases (M ↾ (M.E \ X)) →₀ (α → ℤ)) →ₗ[ℤ] (Bases (M ↾ (M.E \ X)) →₀ ℤ) :=
    Finsupp.mapRange.linearMap σE
  have hΦ0B : ∀ k, Φ0 (vB k) = 0 := by
    intro k
    simp only [Φ0, vB, map_sub, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      hσφ, Finsupp.single_zero, sub_zero]
  have hΦ0μ : ∀ g, Φ0 (μ g) = (J₁.ncard : ℤ) • g := by
    intro g
    ext q
    simp only [Φ0, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, hμ,
      Finsupp.smul_apply, smul_eq_mul]
    rw [map_smul, hx₁, hσE I₁, smul_eq_mul, mul_comm]
  have hdisj : Disjoint (Submodule.span ℤ (range vA)) (Submodule.span ℤ (range vB)) := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB
    have hΦx : Φ0 x = 0 := by
      have : Submodule.span ℤ (range vB) ≤ LinearMap.ker Φ0 := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact hΦ0B k
      exact this hxB
    have hrA : range vA = μ '' R₂ := by
      ext y; simp [vA]
    rw [hrA, Submodule.span_image] at hxA
    obtain ⟨y, -, rfl⟩ := hxA
    rw [hΦ0μ] at hΦx
    have hy : y = 0 := by
      rcases smul_eq_zero.1 hΦx with h | h
      · exact absurd h hk₁
      · exact h
    rw [hy, map_zero]
  have hρtli : LinearIndependent ℤ (ρ ∘ t) := by
    rw [hρt]; exact hA.sum_type hB hdisj
  -- `ρ(L0)` is covered
  have hcover : L0.map ρ ≤ Submodule.span ℤ (range (ρ ∘ t)) := by
    rw [hρt, Set.Sum.elim_range, Submodule.span_union]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hrow, hcol⟩ := (hL0 f).1 hf
    set c := Finsupp.mapDomain Prod.snd f with hc
    have hμc : μ c ∈ Submodule.span ℤ (range vA) := by
      have hrA : range vA = μ '' R₂ := by ext y; simp [vA]
      rw [hrA, Submodule.span_image, hR₂span]
      exact Submodule.mem_map_of_mem hcol
    set g := ρ f - μ c with hg
    have hgq : ∀ q, g q ∈ Submodule.span ℤ (range φ) := by
      intro q
      have e : g q = A₁ (col q f - total (col q f) • Finsupp.single I₁ 1) := by
        simp only [hg, Finsupp.coe_sub, Pi.sub_apply, hρ, colInc_apply, hμ, hc,
          mapDomain_snd_apply, map_sub, map_smul, hx₁]
      rw [e]
      apply hΛ
      rw [total_eq_lc, map_sub, map_smul, ← total_eq_lc, ← total_eq_lc]
      simp [total]
    have hsumg : Finsupp.lsum ℤ (fun _ => (LinearMap.id : (α → ℤ) →ₗ[ℤ] (α → ℤ))) g = 0 := by
      have h1 : Finsupp.lsum ℤ (fun _ => (LinearMap.id : (α → ℤ) →ₗ[ℤ] (α → ℤ))) (ρ f) = 0 := by
        rw [hρ, sum_colInc]; exact hrow
      have h2 : Finsupp.lsum ℤ (fun _ => (LinearMap.id : (α → ℤ) →ₗ[ℤ] (α → ℤ))) (μ c) =
          total c • x₁ := by
        have hlin : (Finsupp.lsum ℤ (fun _ => (LinearMap.id : (α → ℤ) →ₗ[ℤ] (α → ℤ)))) ∘ₗ μ =
            LinearMap.smulRight (Finsupp.linearCombination ℤ
              (fun _ : Bases (M ↾ (M.E \ X)) => (1 : ℤ))) x₁ := by
          apply Finsupp.lhom_ext
          intro q k
          simp [μ, Finsupp.mapRange_single]
        rw [total_eq_lc]
        exact LinearMap.congr_fun hlin c
      have h3 : total c = 0 :=
        total_eq_zero_of_mem_ker (M ↾ (M.E \ X)) hcol
      rw [hg, map_sub, h1, h2, h3, zero_smul, sub_zero]
    have hgdec : g = g.sum (fun q v => Finsupp.single q v - Finsupp.single I₂ v) := by
      rw [Finsupp.sum_sub, Finsupp.sum_single]
      have : g.sum (fun _ v => Finsupp.single I₂ v) = Finsupp.single I₂
          (Finsupp.lsum ℤ (fun _ => (LinearMap.id : (α → ℤ) →ₗ[ℤ] (α → ℤ))) g) := by
        rw [Finsupp.lsum_apply, Finsupp.single_sum]
        rfl
      rw [this, hsumg, Finsupp.single_zero, sub_zero]
    have hgB : g ∈ Submodule.span ℤ (range vB) := by
      rw [hgdec]
      refine Submodule.sum_mem _ (fun q _ => ?_)
      exact hLq q (g q) (hgq q)
    have e : ρ f = μ c + g := by rw [hg]; abel
    rw [e]
    exact Submodule.add_mem_sup hμc hgB
  -- the basis of `L0`, transported back to `ℤ^𝓑(M)`
  obtain ⟨hli, hspan⟩ := basis_of_exact L0 ρ S₁ hS₁li hker t ht hρtli hcover
  refine ⟨(Ψ.symm : _ →ₗ[ℤ] _) '' (S₁ ∪ range t), ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases hz with hz | ⟨i, rfl⟩
    · simp only [hS₁, mem_iUnion, mem_image] at hz
      obtain ⟨q, w, hw, rfl⟩ := hz
      exact sq1_adj hX q (hR₁sq w hw)
    · exact htsq i
  · exact hli.image (by
      rw [LinearMap.ker_eq_bot.2 Ψ.symm.injective]; exact disjoint_bot_right)
  · rw [Submodule.span_image, hspan, hL0def]
    exact Submodule.map_comap_eq_of_surjective Ψ.symm.surjective _

end Prop62

end SquareBasis
