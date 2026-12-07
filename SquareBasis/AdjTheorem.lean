module

public import SquareBasis.AdjConnected
public import SquareBasis.AdjDirectSum
public import SquareBasis.Section8
public import SquareBasis.Exact

/-!
# Theorem 1.2 of the revised paper (Adjacent Square Basis Theorem)

> For every matroid `M` of rank at least `1`, the lattice `ker_ℤ A_M` has a `ℤ`-basis
> consisting of `N - rank A_M` adjacent squares.

The proof follows Section 6 of the paper. Connected matroids are treated by induction on `n`
as in Theorem 4.6: by Tutte's theorem `M ＼ v` or `M ／ v` is connected; if `M ＼ v` is
connected, an adjacent square basis of `M ＼ v` is lifted along a spanning tree of `H₁`
(Lemma 6.3), which is connected by Proposition 6.7 when `k ≥ 2` (when `k = 1` the graph has
one vertex); if `M ／ v` is connected, duality (Lemma 6.1(b)) reduces to the first case for
`M✶`. A general matroid is reduced to connected ones by deleting loops (Lemma 6.1(a)) and
splitting off separators (Proposition 6.2).
-/

@[expose] public section

namespace SquareBasis

open Matroid Set Module TutteFormalization

universe u

variable {α : Type u}

/-- When `k = 1`, the graph `H₁` has one vertex. -/
theorem h1_conn_of_rank_one {M : Matroid α} [M.Finite] {v : α} (hk : natRank M M.E = 1) :
    ∀ a b : basesWith M v, Relation.ReflTransGen (H1Adj M v) a b := by
  intro a b
  have hJ : ∀ c : basesWith M v, c.1.1 = {v} := by
    intro c
    have h1 := vtx_ncard c
    rw [← natRank_ground_eq c.1.2, hk] at h1
    have h0 : (c.1.1 \ {v}).ncard = 0 := by omega
    have hfin : (c.1.1 \ {v}).Finite :=
      M.ground_finite.subset (sdiff_subset.trans c.1.2.subset_ground)
    rw [Set.ncard_eq_zero hfin] at h0
    rw [← vtx_insert c, h0, insert_empty_eq]
  have : a = b := Subtype.ext (Subtype.ext ((hJ a).trans (hJ b).symm))
  rw [this]

/-- The case `M ＼ v` connected in the proof of Theorem 1.2. -/
theorem thm12_delete_case (N : Matroid α) [N.Finite] {v : α} (hN : Conn N) (hv : v ∈ N.E)
    (hne : (N.E \ {v}).Nonempty) (hNd : Conn (N ＼ {v}))
    (hsq : HasAdjSquareBasis (N ＼ {v})) : HasAdjSquareBasis N := by
  obtain ⟨-, hrX⟩ := conn_rk_facts hN hv hne
  have hpos : 1 ≤ natRank N N.E := by
    have h1 := (conn_rk_facts hN hv hne).1
    have h2 : natRank N {v} ≤ natRank N N.E := natRank_mono (singleton_subset_iff.2 hv)
    have : rk N {v} = ((natRank N {v} : ℕ) : ℤ) := rfl
    omega
  rcases Nat.lt_or_ge (natRank N N.E) 2 with h | h
  · exact lemma63 N v hrX (h1_conn_of_rank_one (by omega)) hsq
  · exact lemma63 N v hrX (prop67 hN hv hNd h) hsq

/-- **Theorem 1.2, connected case.** Every connected matroid of rank at least one has an
adjacent square basis. -/
theorem thm12_conn : ∀ (n : ℕ) (M : Matroid α) [M.Finite] [M.RankPos], M.E.ncard = n →
    Conn M → HasAdjSquareBasis M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ hn hM
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  obtain ⟨v, hvB₀⟩ := hB₀.nonempty
  have hv : v ∈ M.E := hB₀.subset_ground hvB₀
  by_cases hne : (M.E \ {v}).Nonempty
  · obtain ⟨hrv, hrX⟩ := conn_rk_facts hM hv hne
    have hlt : (M.E \ {v}).ncard < n := by
      rw [← hn]; exact Set.ncard_sdiff_singleton_lt_of_mem hv M.ground_finite
    rcases tutte_minor hM hv hne with hd | hc
    · -- `M ＼ v` connected
      have : (M ＼ {v}).RankPos := rankPos_delete hrX
      exact thm12_delete_case M hM hv hne hd (ih _ hlt (M ＼ {v}) rfl hd)
    · -- `M ／ v` connected: pass to `M✶`, where `M✶ ＼ v = (M ／ v)✶` is connected
      have hMd : Conn M✶ := (conn_dual M).2 hM
      have hMdv : Conn (M✶ ＼ {v}) := by rw [← dual_contract]; exact (conn_dual _).2 hc
      have hrX' : rk M✶ (M✶.E \ {v}) = rk M✶ M✶.E := by
        have := rk_dual_sdiff_singleton M hv
        rw [hrv] at this
        simp only [dual_ground]
        linarith
      have : M✶.RankPos := by
        refine ⟨fun h => ?_⟩
        have hE := h.compl_isBase_of_dual
        simp only [sdiff_empty] at hE
        have h1 := rk_ground_eq_of_isBase hE
        have h2 := rk_le_ncard M (M.ground_finite.subset (sdiff_subset : M.E \ {v} ⊆ M.E))
        have h3 := Set.ncard_sdiff_singleton_add_one hv M.ground_finite
        have h3' : ((M.E \ {v}).ncard : ℤ) + 1 = M.E.ncard := by exact_mod_cast h3
        linarith
      have : (M✶ ＼ {v}).RankPos := rankPos_delete hrX'
      have hv' : v ∈ M✶.E := by simpa using hv
      have hne' : (M✶.E \ {v}).Nonempty := by simpa using hne
      have hsq := ih _ (by simpa using hlt) (M✶ ＼ {v}) (by simp) hMdv
      exact (hasAdjSquareBasis_dual_iff M).1 (thm12_delete_case M✶ hMd hv' hne' hMdv hsq)
  · -- one element: the ground set is a base
    apply hasAdjSquareBasis_of_isBase_ground
    have hE : M.E = {v} := by
      ext x; simp only [mem_singleton_iff]
      constructor
      · intro hx; by_contra hxv; exact hne ⟨x, hx, hxv⟩
      · rintro rfl; exact hv
    have hB : B₀ = M.E := by
      rw [hE]
      ext x; simp only [mem_singleton_iff]
      constructor
      · intro hx; have := hB₀.subset_ground hx; rw [hE] at this; exact this
      · rintro rfl; exact hvB₀
    exact hB ▸ hB₀

/-- **Theorem 1.2** (existence of an adjacent square basis), along the route of the paper:
delete loops (Lemma 6.1(a)); split off separators (Proposition 6.2); connected matroids by
`thm12_conn`. -/
theorem hasAdjSquareBasis_paper (n : ℕ) :
    ∀ (M : Matroid α) [M.Finite] [M.RankPos], M.E.ncard = n → HasAdjSquareBasis M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ hn
  by_cases hl : ∃ v ∈ M.E, rk M {v} = 0
  · obtain ⟨v, hvE, hv⟩ := hl
    have hrX : rk M (M.E \ {v}) = rk M M.E := by
      have h1 := rk_union_le M {v} (M.E \ {v})
      have h2 := rk_mono M (show M.E \ {v} ⊆ M.E from sdiff_subset)
      rw [union_sdiff_cancel (singleton_subset_iff.2 hvE)] at h1
      linarith
    have : (M ＼ {v}).RankPos := rankPos_delete hrX
    have hlt : (M ＼ {v}).E.ncard < n := by
      rw [delete_ground, ← hn]; exact Set.ncard_sdiff_singleton_lt_of_mem hvE M.ground_finite
    exact lemma61a M hv (ih _ hlt (M ＼ {v}) rfl)
  push Not at hl
  by_cases hconn : Conn M
  · exact thm12_conn _ M rfl hconn
  · simp only [Conn, ConnIn, not_forall, not_or] at hconn
    obtain ⟨Z, hZE, hsplit, hZe, hZE'⟩ := hconn
    have hX : Sep M Z := ⟨hZE, hsplit⟩
    have hZne : Z.Nonempty := ne_empty_iff_nonempty.1 hZe
    have hCne : (M.E \ Z).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro h
      exact hZE' (subset_antisymm hZE (sdiff_eq_empty.1 h))
    have : (M ↾ Z).Finite := restrict_finite (M.ground_finite.subset hZE)
    have : (M ↾ (M.E \ Z)).Finite := restrict_finite (M.ground_finite.subset sdiff_subset)
    have : (M ↾ Z).RankPos := rankPos_restrict hZE hZne hl
    have : (M ↾ (M.E \ Z)).RankPos := rankPos_restrict sdiff_subset hCne hl
    have hlt1 : (M ↾ Z).E.ncard < n := by
      rw [restrict_ground_eq, ← hn]
      exact Set.ncard_lt_ncard (ssubset_of_subset_of_ne hZE hZE') M.ground_finite
    have hlt2 : (M ↾ (M.E \ Z)).E.ncard < n := by
      rw [restrict_ground_eq, ← hn]
      obtain ⟨z, hz⟩ := hZne
      refine Set.ncard_lt_ncard (ssubset_of_subset_of_ne sdiff_subset (fun h => ?_)) M.ground_finite
      have : z ∈ M.E \ Z := by rw [h]; exact hZE hz
      exact this.2 hz
    exact adj_dsum hX (ih _ hlt1 (M ↾ Z) rfl) (ih _ hlt2 (M ↾ (M.E \ Z)) rfl)

/-- **Adjacent Square Basis Theorem** (Theorem 1.2), set form. -/
theorem adjacent_square_basis_theorem_paper (M : Matroid α) [M.Finite] [M.RankPos] :
    ∃ S : Set (Bases M →₀ ℤ), (∀ z ∈ S, IsAdjSquare M z) ∧
      LinearIndependent ℤ (fun z : S => (z : Bases M →₀ ℤ)) ∧
      Submodule.span ℤ S = LinearMap.ker (incidence M) :=
  hasAdjSquareBasis_paper _ M rfl

/-- An adjacent square basis as a finset of `c = codim M` adjacent squares. -/
theorem exists_adjSquare_finset (M : Matroid α) [M.Finite] [M.RankPos] :
    ∃ R : Finset (Bases M →₀ ℤ), (∀ z ∈ R, IsAdjSquare M z) ∧ R.card = codim M ∧
      LinearIndependent ℤ (fun z : R => (z : Bases M →₀ ℤ)) ∧
      Submodule.span ℤ (R : Set (Bases M →₀ ℤ)) = LinearMap.ker (incidence M) := by
  obtain ⟨S, hsq, hli, hspan⟩ := adjacent_square_basis_theorem_paper M
  have hfin : S.Finite := hli.set_finite_of_isNoetherian
  refine ⟨hfin.toFinset, by simpa using hsq, ?_, ?_, by simpa using hspan⟩
  · have := hfin.fintype
    have hr : Set.range (fun z : S => (z : Bases M →₀ ℤ)) = S := Subtype.range_coe
    let bb : Basis S ℤ (LinearMap.ker (incidence M)) :=
      (Basis.span hli).map (LinearEquiv.ofEq _ _ (by rw [hr, hspan]))
    rw [codim, Module.finrank_eq_card_basis bb, Set.Finite.card_toFinset]
  · have := hli.comp (fun z : hfin.toFinset => (⟨z.1, (Set.Finite.mem_toFinset hfin).1 z.2⟩ : S))
      (fun a b h => Subtype.ext (Subtype.mk.inj h))
    exact this

/-- **Theorem 1.2 (Adjacent Square Basis Theorem).** For every finite matroid `M` of rank at
least one, `ker_ℤ A_M` has a `ℤ`-basis consisting of `N - rank A_M` adjacent squares, with
`rank A_M` the rank of the image of `A_M` over `ℤ` (`thm12_Q` in `RankQ.lean` states it with the
rank over `ℚ`, as in the paper). -/
theorem thm12 (M : Matroid α) [M.Finite] [M.RankPos] :
    ∃ R : Finset (Bases M →₀ ℤ), (∀ z ∈ R, IsAdjSquare M z) ∧
      R.card = Nat.card (Bases M) - finrank ℤ (LinearMap.range (incidence M)) ∧
      LinearIndependent ℤ (fun z : R => (z : Bases M →₀ ℤ)) ∧
      Submodule.span ℤ (R : Set (Bases M →₀ ℤ)) = LinearMap.ker (incidence M) := by
  obtain ⟨R, hsq, hc, hli, hspan⟩ := exists_adjSquare_finset M
  exact ⟨R, hsq, hc.trans (codim_eq (M := M)), hli, hspan⟩

/-- The adjacent squares generate `ker_ℤ A_M` (Remark 9.4; this also follows from Wenzel's
work on the Tutte group). -/
theorem span_adjSquares (M : Matroid α) [M.Finite] [M.RankPos] :
    Submodule.span ℤ {z : Bases M →₀ ℤ | IsAdjSquare M z} = LinearMap.ker (incidence M) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    exact IsAdjSquare.mem_ker hz
  · obtain ⟨S, hsq, -, hspan⟩ := adjacent_square_basis_theorem_paper M
    rw [← hspan]
    exact Submodule.span_mono hsq

/-- **Remark 5.4** (Theorem 4.5 from Tutte's path theorem, second form): if `M` and `M ＼ v` are
connected, then `H` is connected, since it contains `H₁` (Proposition 6.7; when `k = 1` it has
one vertex), so `Φ` is connected by Proposition 4.4. -/
theorem thm45_of_tutte {M : Matroid α} [M.Finite] {v : α} (hM : Conn M) (hv : v ∈ M.E)
    (hne : (M.E \ {v}).Nonempty) (hMd : Conn (M ＼ {v})) :
    ∀ x ∈ M.E \ {v}, ∀ y ∈ M.E \ {v}, Relation.ReflTransGen (Linked M✶ v) x y := by
  have hpos : 1 ≤ natRank M M.E := by
    have h1 := (conn_rk_facts hM hv hne).1
    have h2 : natRank M {v} ≤ natRank M M.E := natRank_mono (singleton_subset_iff.2 hv)
    have : rk M {v} = ((natRank M {v} : ℕ) : ℤ) := rfl
    omega
  have hH1 : ∀ a b : basesWith M v, Relation.ReflTransGen (H1Adj M v) a b := by
    rcases Nat.lt_or_ge (natRank M M.E) 2 with h | h
    · exact h1_conn_of_rank_one (by omega)
    · exact prop67 hM hv hMd h
  have hmono : ∀ {a b : basesWith M v}, Relation.ReflTransGen (H1Adj M v) a b →
      Relation.ReflTransGen (HAdj M v) a b := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail hbc.1
  exact (prop44_iff hM hv hne).1 (fun a b => hmono (hH1 a b))

/-- **Corollary 8.1, adjacent form.** `I_M` is the `p`-saturation of an ideal generated by
`c = codim M` binomials `y_{D+a+i} y_{D+b+j} - y_{D+a+j} y_{D+b+i}` of adjacent squares (each
given by `binom_square`). -/
theorem cor81_adj (M : Matroid α) [M.Finite] [M.RankPos] (K : Type*) [Field K] :
    ∃ R : Finset (Bases M →₀ ℤ), (∀ z ∈ R, IsAdjSquare M z) ∧ R.card = codim M ∧
      toricIdeal M K = satP M K (Ideal.span (binom M K '' R)) := by
  obtain ⟨R, hsq, hc, hli, hspan⟩ := exists_adjSquare_finset M
  have h := cor71 (K := K) R (fun z hz => (hsq z hz).isSquare) hc
  exact ⟨R, hsq, hc, h.2.1 (h.1.1 ⟨hli, hspan⟩)⟩

end SquareBasis
