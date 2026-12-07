module

public import SquareBasis.Adjacent
public import TutteFormalization.PathTheorem

/-!
# Section 6 of the revised paper: the graph `H₁` and Tutte's path theorem

Let `M` and `M_d = M ＼ v` be connected. The graph `H₁` is the spanning subgraph of `H` in which
distinct `J, J'` (bases of `M ／ v`, written here as the bases `J + v` of `M` containing `v`)
are adjacent if `|J \ J'| = 1` and `J + j`, `J' + j` are bases of `M_d` for some
`j ∈ X \ (J ∪ J')`.

* `lemma63` — **Lemma 6.3**: lifting an adjacent square basis of `M ＼ v` along a spanning
  tree of `H₁` gives an adjacent square basis of `M` (existence form).
* `lemma64` — **Lemma 6.4**: vertices of `H₁` with the same hyperplane `cl(J)` lie in one
  component of `H₁`.
* `lemma65` — **Lemma 6.5**: for hyperplanes `F ≠ F'` of `M` avoiding `v`, some `J` with
  `cl(J) = F` is adjacent in `H₁` to some `J'` with `cl(J') = F'` if and only if
  `r(F ∩ F') = k - 2` and `X ⊄ F ∪ F'`.
* `extCut_modularCut` — the flats `F` of `P = M ＼ v` with `v ∈ cl_M(F)` form a modular cut of
  `P` (the modular cut of the single-element extension `M` of `P`).
* `vertex_iff` — the vertices of `G_{P,𝒞}` are exactly the hyperplanes of `M` avoiding `v`.
* `edge_of_tutteAdjacent` — the edges of `G_{P,𝒞}`: if the intersection `U = F ∩ F'` of two
  such hyperplanes is an indecomposable flat of corank `2`, then `r(F ∩ F') = k - 2` and
  `X ⊄ F ∪ F'`; `edge_iff` gives both directions.
* `prop67` — **Proposition 6.7**: if `M` and `M ＼ v` are connected and `k ≥ 2`, then `H₁` is
  connected. The proof combines a path of Tutte's path theorem (Theorem 6.6,
  `TutteFormalization.path_theorem`) with Lemmas 6.4 and 6.5.
-/

@[expose] public section

namespace SquareBasis

open Matroid Set TutteFormalization

universe u

variable {α : Type u}

/-! ### Lifting with adjacent squares -/

/-- `a — b` is realized by an adjacent square: some adjacent square `z` has
`π(z) = e_b - e_a`. -/
def AdjSqAdj (M : Matroid α) (v : α) (a b : basesWith M v) : Prop :=
  ∃ z, IsAdjSquare M z ∧ restrictV M v z = Finsupp.single b 1 - Finsupp.single a 1

/-- **Lifting along a deletion, adjacent version** (Theorems 4.2 and 4.3 with adjacent squares).
If `v` is not a coloop, `M ＼ v` has an adjacent square basis, and the bases containing `v` are
connected by edges realized by adjacent squares, then `M` has an adjacent square basis. -/
theorem lift_of_adjSqAdj (M : Matroid α) [M.Finite] (v : α)
    (hv : rk M (M.E \ {v}) = rk M M.E)
    (hconnA : ∀ a b : basesWith M v, Relation.ReflTransGen (AdjSqAdj M v) a b)
    (hN : HasAdjSquareBasis (M ＼ {v})) : HasAdjSquareBasis M := by
  classical
  set N := M ＼ {v} with hNdef
  have hbase : ∀ {B}, N.IsBase B ↔ M.IsBase B ∧ v ∉ B := delete_isBase_iff_of_rk hv
  -- the inclusion of bases
  let ι : Bases N → Bases M := fun B => ⟨B.1, (hbase.1 B.2).1⟩
  have hιinj : Function.Injective ι := by
    intro B B' h
    apply Subtype.ext
    have := congrArg Subtype.val h
    exact this
  let φ : (Bases N →₀ ℤ) →ₗ[ℤ] (Bases M →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ ι
  have hφ : ∀ f, incidence M (φ f) = incidence N f := by
    intro f
    simp only [φ, incidence, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    rfl
  have hφker : ∀ f, φ f ∈ LinearMap.ker (incidence M) ↔ f ∈ LinearMap.ker (incidence N) := by
    intro f; simp only [LinearMap.mem_ker, hφ]
  have hφinj : Function.Injective φ := Finsupp.mapDomain_injective hιinj
  have hφsq : ∀ z, IsAdjSquare N z → IsAdjSquare M (φ z) := by
    rintro z ⟨i, j, B, B', h₁, h₂, h₃, h₄, hij, hBB', hiB, hjB, hiB', hjB', hc, rfl⟩
    refine ⟨i, j, B, B', (hbase.1 h₁).1, (hbase.1 h₂).1, (hbase.1 h₃).1, (hbase.1 h₄).1,
      hij, hBB', hiB, hjB, hiB', hjB', hc, ?_⟩
    simp only [φ, map_add, map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  -- restriction to the bases containing `v`
  set s : Set (Bases M) := basesWith M v with hs
  let ρ : (Bases M →₀ ℤ) →ₗ[ℤ] (s →₀ ℤ) := restrictV M v
  have hρapply : ∀ f (w : s), ρ f w = f w.1 := fun f w => rfl
  set L := LinearMap.ker (incidence M) with hL
  -- the kernel part
  obtain ⟨SN, hSNsq, hSNli, hSNspan⟩ := hN
  set S := (φ : (Bases N →₀ ℤ) → (Bases M →₀ ℤ)) '' SN with hSdef
  have hSli : LinearIndepOn ℤ id S := by
    have h : LinearIndepOn ℤ id SN := hSNli
    exact h.image (by
      rw [LinearMap.ker_eq_bot.2 hφinj]; exact disjoint_bot_right)
  have hSspan : Submodule.span ℤ S = L ⊓ LinearMap.ker ρ := by
    rw [hSdef, Submodule.span_image, hSNspan]
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      refine ⟨(hφker f).2 hf, ?_⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker]
      ext w
      rw [hρapply]
      simp only [φ, Finsupp.lmapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨B, hB⟩
      have := (hbase.1 B.2).2
      have hw := w.2
      rw [← hB] at hw
      exact this hw
    · rintro g ⟨hgL, hgρ⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker] at hgρ
      have hsupp : ↑g.support ⊆ range ι := by
        intro B hB
        have hvB : v ∉ B.1 := by
          intro hvB
          have := congrArg (fun f => f ⟨B, hvB⟩) hgρ
          simp only [hρapply, Finsupp.coe_zero, Pi.zero_apply] at this
          exact (Finsupp.mem_support_iff.1 hB) this
        exact ⟨⟨B.1, hbase.2 ⟨B.2, hvB⟩⟩, rfl⟩
      have hg : φ (Finsupp.comapDomain ι g hιinj.injOn) = g :=
        Finsupp.mapDomain_comapDomain ι hιinj g hsupp
      refine ⟨Finsupp.comapDomain ι g hιinj.injOn, ?_, hg⟩
      rw [SetLike.mem_coe, ← hφker, hg]
      exact hgL
  -- the total of `ρ f` is row `v` of `A_M f`
  let tot : (s →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ : s => (1 : ℤ))
  have htot : ∀ f, tot (ρ f) = incidence M f v := by
    have : tot ∘ₗ ρ = (LinearMap.proj v) ∘ₗ incidence M := by
      apply Finsupp.lhom_ext
      intro B c
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
        Function.eval, incidence, Finsupp.linearCombination_single, Pi.smul_apply,
        Set.indicator_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hvB : v ∈ B.1
      · have : ρ (Finsupp.single B c) = Finsupp.single ⟨B, hvB⟩ c := by
          ext w
          rw [hρapply]
          simp only [Finsupp.single_apply]
          by_cases hw : B = w.1
          · simp [hw]
          · have : (⟨B, hvB⟩ : s) ≠ w := fun h => hw (congrArg Subtype.val h)
            simp [hw, this]
        rw [this]
        simp [tot, hvB]
      · have : ρ (Finsupp.single B c) = 0 := by
          ext w
          rw [hρapply]
          simp only [Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
          have : B ≠ w.1 := fun h => hvB (h ▸ w.2)
          simp [this]
        rw [this]
        simp [hvB]
    intro f
    exact LinearMap.congr_fun this f
  have hcover0 : L.map ρ ≤ LinearMap.ker tot := by
    rintro _ ⟨f, hf, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hf ⊢
    rw [htot, hf]; rfl
  -- the edge part
  have hfinal : ∀ {ι' : Type u} (t : ι' → Bases M →₀ ℤ), (∀ i, IsAdjSquare M (t i)) →
      LinearIndependent ℤ (ρ ∘ t) → L.map ρ ≤ Submodule.span ℤ (range (ρ ∘ t)) →
      HasAdjSquareBasis M := by
    intro ι' t htsq hρt hcov
    obtain ⟨hli, hspan⟩ := basis_of_exact L ρ S hSli hSspan t (fun i => (htsq i).mem_ker)
      hρt hcov
    refine ⟨S ∪ range t, ?_, hli, hspan⟩
    rintro z (⟨f, hf, rfl⟩ | ⟨i, rfl⟩)
    · exact hφsq f (hSNsq f hf)
    · exact htsq i
  by_cases hsne : Nonempty s
  · obtain ⟨r⟩ := hsne
    let Adj : s → s → Prop := AdjSqAdj M v
    have hconn : ∀ B : s, Relation.ReflTransGen Adj r B := fun B => hconnA r B
    obtain ⟨p, hpAdj, hli, hspan⟩ := graph_basis r Adj hconn
    choose t htsq hρt using hpAdj
    refine hfinal t htsq ?_ ?_
    · have : ρ ∘ t = fun a : {a // a ≠ r} => Finsupp.single a.1 (1 : ℤ) - Finsupp.single (p a) 1 :=
        funext hρt
      rw [this]; exact hli
    · have : ρ ∘ t = fun a : {a // a ≠ r} => Finsupp.single a.1 (1 : ℤ) - Finsupp.single (p a) 1 :=
        funext hρt
      rw [this, hspan]; exact hcover0
  · have hempty : IsEmpty s := not_nonempty_iff.1 hsne
    refine hfinal (ι' := PEmpty) (fun x => x.elim) (fun x => x.elim)
      (linearIndependent_empty_type) ?_
    rintro _ ⟨f, -, rfl⟩
    have : ρ f = 0 := by ext w; exact isEmptyElim w
    rw [this]
    exact Submodule.zero_mem _



/-! ### The graph `H₁` and Lemma 6.3 -/

/-- The graph `H₁`: distinct `J + v`, `J' + v` are adjacent if `|J \ J'| = 1` and `J + j`,
`J' + j` are bases of `M ＼ v` for some `j ∉ J ∪ J'`. -/
def H1Adj (M : Matroid α) (v : α) (a b : basesWith M v) : Prop :=
  HAdj M v a b ∧ ((a.1.1 \ {v}) \ (b.1.1 \ {v})).encard = 1

theorem h1Adj_symm {M : Matroid α} [M.Finite] {v : α} {a b : basesWith M v}
    (h : H1Adj M v a b) : H1Adj M v b a := by
  refine ⟨hAdj_symm h.1, ?_⟩
  have hva : v ∈ a.1.1 := a.2
  have hvb : v ∈ b.1.1 := b.2
  have hfa : (a.1.1 \ {v}).Finite := M.ground_finite.subset (sdiff_subset.trans a.1.2.subset_ground)
  have hfb : (b.1.1 \ {v}).Finite := M.ground_finite.subset (sdiff_subset.trans b.1.2.subset_ground)
  have hJa : insert v (a.1.1 \ {v}) = a.1.1 := by rw [insert_sdiff_singleton, insert_eq_of_mem hva]
  have hJb : insert v (b.1.1 \ {v}) = b.1.1 := by rw [insert_sdiff_singleton, insert_eq_of_mem hvb]
  have hb₁ : M.IsBase (insert v (a.1.1 \ {v})) := by rw [hJa]; exact a.1.2
  have hb₃ : M.IsBase (insert v (b.1.1 \ {v})) := by rw [hJb]; exact b.1.2
  have hc := ncard_eq_of_isBase_insert hb₁ hb₃ (fun h => h.2 rfl) (fun h => h.2 rfl)
    (M.ground_finite.subset hb₁.subset_ground) (M.ground_finite.subset hb₃.subset_ground)
  rw [← encard_sdiff_comm hfa hfb hc]
  exact h.2

/-- An edge of `H₁` is realized by the adjacent square `z_{v,j;J,J'}`. -/
theorem adjSqAdj_of_h1Adj {M : Matroid α} [M.Finite] {v : α} {a b : basesWith M v}
    (h : H1Adj M v a b) : AdjSqAdj M v a b := by
  classical
  obtain ⟨⟨hab, j, hja, hjb, hja', hjb'⟩, hcard⟩ := h
  have hva : v ∈ a.1.1 := a.2
  have hvb : v ∈ b.1.1 := b.2
  set J := a.1.1 \ {v} with hJ
  set J' := b.1.1 \ {v} with hJ'
  have hJa : insert v J = a.1.1 := by rw [hJ, insert_sdiff_singleton, insert_eq_of_mem hva]
  have hJb : insert v J' = b.1.1 := by rw [hJ', insert_sdiff_singleton, insert_eq_of_mem hvb]
  have hb₁ : M.IsBase (insert v J) := hJa ▸ a.1.2
  have hb₃ : M.IsBase (insert v J') := hJb ▸ b.1.2
  have hvj : v ≠ j := fun h => hja (h ▸ hva)
  have hJJ' : J' ≠ J := by
    intro h
    apply hab
    apply Subtype.ext; apply Subtype.ext
    rw [← hJa, ← hJb, h]
  have hfa : J.Finite := M.ground_finite.subset (sdiff_subset.trans a.1.2.subset_ground)
  have hfb : J'.Finite := M.ground_finite.subset (sdiff_subset.trans b.1.2.subset_ground)
  have hc := ncard_eq_of_isBase_insert hb₁ hb₃ (fun h => h.2 rfl) (fun h => h.2 rfl)
    (M.ground_finite.subset hb₁.subset_ground) (M.ground_finite.subset hb₃.subset_ground)
  have hcard' : (J' \ J).encard = 1 := by
    rw [← encard_sdiff_comm hfa hfb hc]; exact hcard
  refine ⟨_, ⟨v, j, J', J, hb₃, hjb', hb₁, hja', hvj, hJJ', fun h => h.2 rfl,
    fun h => hjb h.1, fun h => h.2 rfl, fun h => hja h.1, hcard', rfl⟩, ?_⟩
  ext w
  have hw := w.2
  simp only [map_add, map_sub, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply,
    Pi.sub_apply, restrictV_apply, Finsupp.single_apply]
  have n2 : (⟨insert j J', hjb'⟩ : Bases M) ≠ w.1 := by
    intro h; rw [← h] at hw
    rcases hw with h' | h'
    · exact hvj h'
    · exact h'.2 rfl
  have n4 : (⟨insert j J, hja'⟩ : Bases M) ≠ w.1 := by
    intro h; rw [← h] at hw
    rcases hw with h' | h'
    · exact hvj h'
    · exact h'.2 rfl
  have e1 : ((⟨insert v J', hb₃⟩ : Bases M) = w.1) ↔ (b = w) := by
    constructor
    · intro h; apply Subtype.ext; rw [← h]; exact Subtype.ext hJb.symm
    · intro h; rw [← h]; exact Subtype.ext hJb
  have e3 : ((⟨insert v J, hb₁⟩ : Bases M) = w.1) ↔ (a = w) := by
    constructor
    · intro h; apply Subtype.ext; rw [← h]; exact Subtype.ext hJa.symm
    · intro h; rw [← h]; exact Subtype.ext hJa
  simp only [e1, e3, n2, n4, ite_false, sub_zero, add_zero]

/-- **Lemma 6.3**, in the form used in the proof of Theorem 1.2: if `v` is not a coloop, `H₁`
is connected and `M ＼ v` has an adjacent square basis, then the construction of Theorems 4.2
and 4.3 along a spanning tree of `H₁` (the tree chosen by `graph_basis`) gives an adjacent
square basis of `M`. -/
theorem lemma63 (M : Matroid α) [M.Finite] (v : α) (hv : rk M (M.E \ {v}) = rk M M.E)
    (hH : ∀ a b : basesWith M v, Relation.ReflTransGen (H1Adj M v) a b)
    (hN : HasAdjSquareBasis (M ＼ {v})) : HasAdjSquareBasis M := by
  have hmono : ∀ {a b : basesWith M v}, Relation.ReflTransGen (H1Adj M v) a b →
      Relation.ReflTransGen (AdjSqAdj M v) a b := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (adjSqAdj_of_h1Adj hbc)
  exact lift_of_adjSqAdj M v hv (fun a b => hmono (hH a b)) hN

/-! ### Elementary facts on the vertices -/

section Vertices

variable {M : Matroid α} [M.Finite] {v : α}

theorem insert_sdiff_singleton_of_notMem {J : Set α} (hvJ : v ∉ J) : insert v J \ {v} = J := by
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact absurd h hx
    · exact h
  · intro hx
    exact ⟨Or.inr hx, fun h => hvJ (h ▸ hx)⟩

theorem natRank_eq_of_rk_eq {N : Matroid α} {X Y : Set α} (h : rk N X = rk N Y) :
    natRank N X = natRank N Y := Int.ofNat_inj.1 h

omit [M.Finite] in
/-- `J = (J + v) - v` for a vertex `J + v`. -/
theorem vtx_mem (a : basesWith M v) : v ∈ a.1.1 := a.2

omit [M.Finite] in
theorem vtx_insert (a : basesWith M v) : insert v (a.1.1 \ {v}) = a.1.1 := by
  rw [insert_sdiff_singleton, insert_eq_of_mem (vtx_mem a)]

omit [M.Finite] in
theorem vtx_indep (a : basesWith M v) : M.Indep (a.1.1 \ {v}) :=
  a.1.2.indep.subset sdiff_subset

omit [M.Finite] in
theorem vtx_notMem_closure (a : basesWith M v) : v ∉ M.closure (a.1.1 \ {v}) := by
  have h := (vtx_indep a).insert_indep_iff_of_notMem (e := v) (fun h => h.2 rfl)
  rw [vtx_insert] at h
  exact (h.1 a.1.2.indep).2

/-- If `J` is independent, `x ∈ E \ cl(J)` and `|J| + 1 = k`, then `J + x` is a basis. -/
theorem isBase_insert_of_notMem_closure {B J : Set α} {x : α} (hB : M.IsBase B)
    (hJ : M.Indep J) (hx : x ∈ M.E) (hxJ : x ∉ M.closure J) (hcard : J.ncard + 1 = B.ncard) :
    M.IsBase (insert x J) := by
  have hxJ' : x ∉ J := fun h => hxJ (M.subset_closure J hJ.subset_ground h)
  have hind : M.Indep (insert x J) := (hJ.insert_indep_iff_of_notMem hxJ').2 ⟨hx, hxJ⟩
  apply isBase_of_indep_ncard hind
  rw [rk_ground_eq_of_isBase hB, Set.ncard_insert_of_notMem hxJ'
    (M.ground_finite.subset hJ.subset_ground)]
  omega

theorem vtx_ncard (a : basesWith M v) : (a.1.1 \ {v}).ncard + 1 = a.1.1.ncard := by
  have := Set.ncard_insert_of_notMem (fun h : v ∈ a.1.1 \ {v} => h.2 rfl)
    (M.ground_finite.subset (sdiff_subset.trans a.1.2.subset_ground))
  rw [vtx_insert] at this
  omega

omit [M.Finite] in
/-- The rank of `M` is `natRank M M.E`, the size of any basis. -/
theorem natRank_ground_eq {B : Set α} (hB : M.IsBase B) : natRank M M.E = B.ncard :=
  natRank_eq_ncard_of_isBasis hB.isBasis_ground

omit [M.Finite] in
theorem natRank_indep {I : Set α} (hI : M.Indep I) : natRank M I = I.ncard :=
  natRank_eq_ncard_of_isBasis hI.isBasis_self

/-- `cl(J)` is a hyperplane of `M` avoiding `v`. -/
theorem vtx_isHyperplane (a : basesWith M v) : IsHyperplane M (M.closure (a.1.1 \ {v})) := by
  apply isHyperplane_of_natRank (M.isFlat_closure _)
  rw [natRank_closure, natRank_indep (vtx_indep a), natRank_ground_eq a.1.2, vtx_ncard]

/-- `J + x` is a basis iff `x ∉ cl(J)`, for `x ∈ E` with `x ∉ J`. -/
theorem vtx_isBase_insert_iff (a : basesWith M v) {x : α} (hx : x ∈ M.E) :
    M.IsBase (insert x (a.1.1 \ {v})) ↔ x ∉ M.closure (a.1.1 \ {v}) := by
  constructor
  · intro h hxc
    have hxJ : x ∉ a.1.1 \ {v} := by
      intro hxJ
      have h1 := h.ncard_eq_ncard_of_isBase a.1.2
      rw [insert_eq_of_mem hxJ] at h1
      have := vtx_ncard a
      omega
    exact ((vtx_indep a).insert_indep_iff_of_notMem hxJ).1 h.indep |>.2 hxc
  · intro hxc
    exact isBase_insert_of_notMem_closure a.1.2 (vtx_indep a) hx hxc (vtx_ncard a)

/-- A vertex built from an independent `J` with `v ∉ cl(J)` and `|J| = k - 1`. -/
noncomputable def mkVtx (B : Set α) (hB : M.IsBase B) (J : Set α) (hJ : M.Indep J)
    (hv : v ∈ M.E) (hvJ : v ∉ M.closure J) (hcard : J.ncard + 1 = B.ncard) : basesWith M v :=
  ⟨⟨insert v J, isBase_insert_of_notMem_closure hB hJ hv hvJ hcard⟩, mem_insert _ _⟩

theorem mkVtx_J {B : Set α} {hB : M.IsBase B} {J : Set α} {hJ : M.Indep J} {hv : v ∈ M.E}
    {hvJ : v ∉ M.closure J} {hcard : J.ncard + 1 = B.ncard} :
    (mkVtx B hB J hJ hv hvJ hcard).1.1 \ {v} = J :=
  insert_sdiff_singleton_of_notMem (fun h => hvJ (M.subset_closure J hJ.subset_ground h))

end Vertices

/-! ### Lemma 6.4 -/

/-- **Lemma 6.4.** If `cl(J) = cl(J')` and `|J \ J'| = 1`, then `J` and `J'` are adjacent in
`H₁`; consequently, for each hyperplane `F` of `M` avoiding `v`, the vertices `J` with
`cl(J) = F` lie in one component of `H₁`. -/
theorem lemma64_edge {M : Matroid α} [M.Finite] {v : α} (hv : rk M (M.E \ {v}) = rk M M.E)
    {a b : basesWith M v} (hab : M.closure (a.1.1 \ {v}) = M.closure (b.1.1 \ {v}))
    (hne : a ≠ b) (hcard : ((a.1.1 \ {v}) \ (b.1.1 \ {v})).encard = 1) : H1Adj M v a b := by
  set F := M.closure (a.1.1 \ {v}) with hF
  -- an element `j ∈ X \ F`, since `X` spans `M`
  obtain ⟨B₀, hB₀⟩ := (M ＼ {v}).exists_isBase
  rw [delete_isBase_iff_of_rk hv] at hB₀
  have hB₀F : ¬ B₀ ⊆ F := by
    intro hsub
    have h1 : M.E ⊆ F := by
      rw [← hB₀.1.closure_eq, hF, ← M.closure_closure (a.1.1 \ {v})]
      exact M.closure_subset_closure hsub
    exact vtx_notMem_closure a (h1 (a.1.2.subset_ground a.2))
  obtain ⟨j, hjB₀, hjF⟩ := not_subset.1 hB₀F
  have hjE : j ∈ M.E := hB₀.1.subset_ground hjB₀
  have hjv : j ≠ v := fun h => hB₀.2 (h ▸ hjB₀)
  have hjF' : j ∉ M.closure (b.1.1 \ {v}) := hab ▸ hjF
  have hja : j ∉ a.1.1 := by
    rw [← vtx_insert a]
    rintro (h | h)
    · exact hjv h
    · exact hjF (M.subset_closure _ (vtx_indep a).subset_ground h)
  have hjb : j ∉ b.1.1 := by
    rw [← vtx_insert b]
    rintro (h | h)
    · exact hjv h
    · exact hjF' (M.subset_closure _ (vtx_indep b).subset_ground h)
  exact ⟨⟨hne, j, hja, hjb, (vtx_isBase_insert_iff a hjE).2 hjF,
    (vtx_isBase_insert_iff b hjE).2 hjF'⟩, hcard⟩

/-- **Lemma 6.4**, second assertion. -/
theorem lemma64 {M : Matroid α} [M.Finite] {v : α} (hvE : v ∈ M.E)
    (hv : rk M (M.E \ {v}) = rk M M.E) (a b : basesWith M v)
    (hab : M.closure (a.1.1 \ {v}) = M.closure (b.1.1 \ {v})) :
    Relation.ReflTransGen (H1Adj M v) a b := by
  classical
  set F := M.closure (a.1.1 \ {v}) with hF
  have hFE : F ⊆ M.E := M.closure_subset_ground _
  -- the vertices with `cl(J) = F` are the bases of `M | F`
  have hbas : ∀ c : basesWith M v, M.closure (c.1.1 \ {v}) = F → (M ↾ F).IsBase (c.1.1 \ {v}) := by
    intro c hc
    rw [isBase_restrict_iff hFE, ← hc]
    exact (vtx_indep c).isBasis_closure
  have ha := hbas a rfl
  have main : ∀ n, ∀ b : basesWith M v, M.closure (b.1.1 \ {v}) = F →
      ((b.1.1 \ {v}) \ (a.1.1 \ {v})).ncard = n → Relation.ReflTransGen (H1Adj M v) a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro b hbF hn
    have hb := hbas b hbF
    by_cases hJ : b.1.1 \ {v} ⊆ a.1.1 \ {v}
    · have e := hb.eq_of_subset_isBase ha hJ
      have : b = a := by
        apply Subtype.ext; apply Subtype.ext
        rw [← vtx_insert b, ← vtx_insert a, e]
      rw [this]
    obtain ⟨e, heb, hea⟩ := not_subset.1 hJ
    obtain ⟨y, ⟨hya, hyb⟩, hb'⟩ := hb.exchange ha ⟨heb, hea⟩
    set J' := insert y ((b.1.1 \ {v}) \ {e}) with hJ'
    have hJ'basis : M.IsBasis J' F := by rwa [isBase_restrict_iff hFE] at hb'
    have hJ'cl : M.closure J' = F := by
      rw [hJ'basis.closure_eq_closure, hF, M.closure_closure]
    have hcardJ' : J'.ncard + 1 = b.1.1.ncard := by
      rw [hb'.ncard_eq_ncard_of_isBase hb]; exact vtx_ncard b
    let b' : basesWith M v := mkVtx b.1.1 b.1.2 J' hJ'basis.indep hvE
      (by rw [hJ'cl]; exact vtx_notMem_closure a) hcardJ'
    have hb'J : b'.1.1 \ {v} = J' := mkVtx_J
    have hfin : ((b.1.1 \ {v}) \ (a.1.1 \ {v})).Finite :=
      M.ground_finite.subset (sdiff_subset.trans (sdiff_subset.trans b.1.2.subset_ground))
    have hlt : ((b'.1.1 \ {v}) \ (a.1.1 \ {v})).ncard < n := by
      rw [← hn, hb'J]
      apply Set.ncard_lt_ncard _ hfin
      refine ⟨?_, fun h => ?_⟩
      · rintro x ⟨hx, hxa⟩
        rcases hx with rfl | ⟨hxb, -⟩
        · exact absurd hya hxa
        · exact ⟨hxb, hxa⟩
      · have := h ⟨heb, hea⟩
        rcases this.1 with h' | h'
        · rw [h'] at hea; exact hea hya
        · exact h'.2 rfl
    refine (ih _ hlt b' (by rw [hb'J, hJ'cl]) rfl).tail ?_
    -- the edge `b' — b`
    apply lemma64_edge hv (by rw [hb'J, hJ'cl, hbF])
    · intro h
      apply hyb
      have : y ∈ b'.1.1 \ {v} := by rw [hb'J]; exact mem_insert _ _
      rw [h] at this
      exact this
    · rw [hb'J]
      have : J' \ (b.1.1 \ {v}) = {y} := by
        ext x
        simp only [hJ', mem_sdiff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨h | ⟨h, -⟩, hx⟩
          · exact h
          · exact absurd h hx
        · rintro rfl
          exact ⟨Or.inl rfl, hyb⟩
      rw [this, encard_singleton]
  exact main _ b hab.symm rfl

/-! ### Lemma 6.5 -/

section Lemma65

variable {M : Matroid α} [M.Finite] {v : α}

omit [M.Finite] in
theorem hyperplane_not_subset {F F' : Set α} (hF : IsHyperplane M F) (hF' : IsHyperplane M F')
    (hne : F ≠ F') : ¬ F ⊆ F' := by
  intro h
  rcases hF.2.2 F' hF'.1 h with heq | heq
  · exact hne heq.symm
  · exact hF'.2.1 heq

theorem natRank_hyperplane {F : Set α} (hF : IsHyperplane M F) :
    natRank M F + 1 = natRank M M.E := hyperplane_natRank hF

/-- **Lemma 6.5.** Let `F ≠ F'` be hyperplanes of `M` avoiding `v`. Some `J` with `cl(J) = F`
is adjacent in `H₁` to some `J'` with `cl(J') = F'` if and only if `r(F ∩ F') = k - 2` and
`X ⊄ F ∪ F'`. -/
theorem lemma65 (hvE : v ∈ M.E) {F F' : Set α} (hF : IsHyperplane M F)
    (hF' : IsHyperplane M F') (hvF : v ∉ F) (hvF' : v ∉ F') (hne : F ≠ F') :
    (∃ a b : basesWith M v, M.closure (a.1.1 \ {v}) = F ∧ M.closure (b.1.1 \ {v}) = F' ∧
        H1Adj M v a b) ↔
      natRank M (F ∩ F') + 2 = natRank M M.E ∧ ¬ (M.E \ {v} ⊆ F ∪ F') := by
  classical
  have hFr := natRank_hyperplane hF
  have hF'r := natRank_hyperplane hF'
  have hU : M.IsFlat (F ∩ F') := flat_inter hF.1 hF'.1
  have hUF : F ∩ F' ⊂ F := ⟨inter_subset_left, fun h => hyperplane_not_subset hF hF' hne
    (h.trans inter_subset_right)⟩
  have hUlt := natRank_lt_of_flat_ssubset hU hF.1 hUF
  constructor
  · rintro ⟨a, b, haF, hbF, ⟨-, j, hja, hjb, hja', hjb'⟩, hcard⟩
    -- `T = J ∩ J'` is independent of size `k - 2` and lies in `F ∩ F'`
    set J := a.1.1 \ {v}
    set J' := b.1.1 \ {v}
    have hfJ : J.Finite := M.ground_finite.subset ((vtx_indep a).subset_ground)
    have hT : M.Indep (J ∩ J') := (vtx_indep a).subset inter_subset_left
    have hTU : J ∩ J' ⊆ F ∩ F' := by
      refine subset_inter ?_ ?_
      · rw [← haF]; exact inter_subset_left.trans (M.subset_closure _ (vtx_indep a).subset_ground)
      · rw [← hbF]; exact inter_subset_right.trans (M.subset_closure _ (vtx_indep b).subset_ground)
    have hTc : (J ∩ J').ncard + 1 = J.ncard := by
      have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard J J' hfJ
      have h2 : (J \ J').ncard = 1 := by
        have := (hfJ.subset (sdiff_subset : J \ J' ⊆ J)).cast_ncard_eq
        rw [hcard] at this
        exact_mod_cast this
      omega
    have hTr : natRank M (J ∩ J') ≤ natRank M (F ∩ F') := natRank_mono hTU
    rw [natRank_indep hT] at hTr
    have hJk : J.ncard + 1 = a.1.1.ncard := vtx_ncard a
    have hk := natRank_ground_eq a.1.2
    refine ⟨by omega, fun hsub => ?_⟩
    have hjE : j ∈ M.E := hja'.subset_ground (mem_insert _ _)
    have hjv : j ≠ v := fun h => hja (h ▸ vtx_mem a)
    rcases hsub ⟨hjE, hjv⟩ with h | h
    · exact (vtx_isBase_insert_iff a hjE).1 hja' (haF ▸ h)
    · exact (vtx_isBase_insert_iff b hjE).1 hjb' (hbF ▸ h)
  · rintro ⟨hr, hX⟩
    obtain ⟨j, ⟨hjE, hjv⟩, hjFF⟩ := not_subset.1 hX
    have hjF : j ∉ F := fun h => hjFF (Or.inl h)
    have hjF' : j ∉ F' := fun h => hjFF (Or.inr h)
    obtain ⟨T, hT⟩ := M.exists_isBasis (F ∩ F') hU.subset_ground
    have hTcl : M.closure T = F ∩ F' := by rw [hT.closure_eq_closure, hU.closure]
    have hTr : T.ncard + 2 = natRank M M.E := by rw [← natRank_eq_ncard_of_isBasis hT]; exact hr
    obtain ⟨x, hxF, hxF'⟩ := not_subset.1 (hyperplane_not_subset hF hF' hne)
    obtain ⟨y, hyF', hyF⟩ := not_subset.1 (hyperplane_not_subset hF' hF (Ne.symm hne))
    have hxU : x ∉ M.closure T := by rw [hTcl]; exact fun h => hxF' h.2
    have hyU : y ∉ M.closure T := by rw [hTcl]; exact fun h => hyF h.1
    have hxT : x ∉ T := fun h => hxU (M.subset_closure T hT.indep.subset_ground h)
    have hyT : y ∉ T := fun h => hyU (M.subset_closure T hT.indep.subset_ground h)
    have hxE : x ∈ M.E := hF.1.subset_ground hxF
    have hyE : y ∈ M.E := hF'.1.subset_ground hyF'
    have hJ : M.Indep (insert x T) := (hT.indep.insert_indep_iff_of_notMem hxT).2 ⟨hxE, hxU⟩
    have hJ' : M.Indep (insert y T) := (hT.indep.insert_indep_iff_of_notMem hyT).2 ⟨hyE, hyU⟩
    have hTfin : T.Finite := M.ground_finite.subset hT.indep.subset_ground
    have hJc : (insert x T).ncard = T.ncard + 1 := Set.ncard_insert_of_notMem hxT hTfin
    have hJ'c : (insert y T).ncard = T.ncard + 1 := Set.ncard_insert_of_notMem hyT hTfin
    have hTF : T ⊆ F := hT.subset.trans inter_subset_left
    have hTF' : T ⊆ F' := hT.subset.trans inter_subset_right
    -- `cl(T + x) = F` and `cl(T + y) = F'`
    have hclJ : M.closure (insert x T) = F := by
      apply flat_eq_of_subset_of_natRank_le (M.isFlat_closure _) hF.1
      · rw [← hF.1.closure]; exact M.closure_subset_closure (insert_subset hxF hTF)
      · rw [natRank_closure, natRank_indep hJ]; omega
    have hclJ' : M.closure (insert y T) = F' := by
      apply flat_eq_of_subset_of_natRank_le (M.isFlat_closure _) hF'.1
      · rw [← hF'.1.closure]; exact M.closure_subset_closure (insert_subset hyF' hTF')
      · rw [natRank_closure, natRank_indep hJ']; omega
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hBk := natRank_ground_eq hB
    let a : basesWith M v := mkVtx B hB (insert x T) hJ hvE (hclJ ▸ hvF) (by omega)
    let b : basesWith M v := mkVtx B hB (insert y T) hJ' hvE (hclJ' ▸ hvF') (by omega)
    have haJ : a.1.1 \ {v} = insert x T := mkVtx_J
    have hbJ : b.1.1 \ {v} = insert y T := mkVtx_J
    have hxy : x ≠ y := fun h => hxF' (h ▸ hyF')
    refine ⟨a, b, by rw [haJ, hclJ], by rw [hbJ, hclJ'], ⟨?_, j, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro h
      have : x ∈ b.1.1 \ {v} := by rw [← h, haJ]; exact mem_insert _ _
      rw [hbJ] at this
      rcases this with h' | h'
      · exact hxy h'
      · exact hxT h'
    · rw [← vtx_insert a, haJ]
      rintro (h | h | h)
      · exact hjv h
      · exact hjF (h ▸ hxF)
      · exact hjF (hTF h)
    · rw [← vtx_insert b, hbJ]
      rintro (h | h | h)
      · exact hjv h
      · exact hjF' (h ▸ hyF')
      · exact hjF' (hTF' h)
    · rw [haJ]
      exact isBase_insert_of_notMem_closure hB hJ hjE (hclJ ▸ hjF) (by omega)
    · rw [hbJ]
      exact isBase_insert_of_notMem_closure hB hJ' hjE (hclJ' ▸ hjF') (by omega)
    · rw [haJ, hbJ]
      have : insert x T \ insert y T = {x} := by
        ext z
        simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
        constructor
        · rintro ⟨h | h, -, h'⟩
          · exact h
          · exact absurd h h'
        · rintro rfl
          exact ⟨Or.inl rfl, hxy, hxT⟩
      rw [this, encard_singleton]

end Lemma65

/-! ### The modular cut of the extension, and the graph `G_{P,𝒞}` -/

section Tutte

variable {M : Matroid α} [M.Finite] {v : α}

/-- The modular cut `𝒞` of `P = M ＼ v` corresponding to the single-element extension `M`:
the flats `F` of `P` with `v ∈ cl_M(F)`. -/
def extCut (M : Matroid α) (v : α) : Set (Set α) :=
  {F | (M ＼ {v}).IsFlat F ∧ v ∈ M.closure F}

omit [M.Finite] in
theorem natRank_delete_singleton {X : Set α} (hX : X ⊆ M.E \ {v}) :
    natRank (M ＼ {v}) X = natRank M X := natRank_delete M {v} X hX

omit [M.Finite] in
theorem subset_of_isFlat_delete {F : Set α} (hF : (M ＼ {v}).IsFlat F) : F ⊆ M.E \ {v} := by
  simpa using hF.subset_ground

/-- `v ∈ cl(X)` iff adding `v` does not raise the rank. -/
theorem mem_closure_iff_natRank (hvE : v ∈ M.E) (X : Set α) :
    v ∈ M.closure X ↔ natRank M (insert v X) = natRank M X := by
  constructor
  · intro h
    rw [← natRank_closure M (insert v X), closure_insert_eq_of_mem_closure h, natRank_closure]
  · intro h
    by_contra hv
    have h1 := M.eRk_insert_eq_add_one (e := v) (X := X) ⟨hvE, hv⟩
    rw [← cast_natRank, ← cast_natRank, h] at h1
    have : ((natRank M X : ℕ) : ℕ∞) + 1 = ((natRank M X + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    rw [this] at h1
    have := ENat.natCast_inj.1 h1
    omega

/-- `𝒞` is a modular cut of `P` (Oxley, Section 7.2). -/
theorem extCut_modularCut (hvE : v ∈ M.E) : ModularCut (M ＼ {v}) (extCut M v) where
  isFlat F hF := hF.1
  upward F G hF hG hFG := ⟨hG, M.closure_subset_closure hFG hF.2⟩
  inter_mem F G hF hG hmod := by
    refine ⟨flat_inter hF.1 hG.1, ?_⟩
    have hFX := subset_of_isFlat_delete hF.1
    have hGX := subset_of_isFlat_delete hG.1
    have hIX : F ∩ G ⊆ M.E \ {v} := inter_subset_left.trans hFX
    have hUX : F ∪ G ⊆ M.E \ {v} := union_subset hFX hGX
    -- the modular equation in `M`
    have hmodN : natRank M F + natRank M G = natRank M (F ∩ G) + natRank M (F ∪ G) := by
      have h := hmod.2.2
      have hcl : (M ＼ {v}).eRk ((M ＼ {v}).closure (F ∪ G)) = (M ＼ {v}).eRk (F ∪ G) :=
        (M ＼ {v}).eRk_closure_eq _
      rw [hcl, ← cast_natRank, ← cast_natRank, ← cast_natRank, ← cast_natRank] at h
      have h' : natRank (M ＼ {v}) F + natRank (M ＼ {v}) G =
          natRank (M ＼ {v}) (F ∩ G) + natRank (M ＼ {v}) (F ∪ G) := by exact_mod_cast h
      rwa [natRank_delete_singleton hFX, natRank_delete_singleton hGX,
        natRank_delete_singleton hIX, natRank_delete_singleton hUX] at h'
    have hFv : v ∈ M.closure F := hF.2
    have hGv : v ∈ M.closure G := hG.2
    rw [mem_closure_iff_natRank hvE] at hFv hGv ⊢
    have hsub := natRank_submodular M (insert v F) (insert v G)
    have e1 : insert v F ∩ insert v G = insert v (F ∩ G) := (insert_inter_distrib _ _ _).symm
    rw [e1, hFv, hGv] at hsub
    have h2 : natRank M (F ∪ G) ≤ natRank M (M.closure (insert v F ∪ insert v G)) := by
      rw [natRank_closure]
      exact natRank_mono (union_subset_union (subset_insert _ _) (subset_insert _ _))
    have h3 : natRank M (F ∩ G) ≤ natRank M (insert v (F ∩ G)) := natRank_mono (subset_insert _ _)
    omega

/-- The vertices of `G_{P,𝒞}` are exactly the hyperplanes of `M` avoiding `v`. -/
theorem vertex_iff (hv : rk M (M.E \ {v}) = rk M M.E) {H : Set α} :
    (IsHyperplane (M ＼ {v}) H ∧ H ∉ extCut M v) ↔ (IsHyperplane M H ∧ v ∉ H) := by
  have hEr : natRank (M ＼ {v}) (M ＼ {v}).E = natRank M M.E := by
    rw [delete_ground, natRank_delete_singleton subset_rfl]
    exact natRank_eq_of_rk_eq hv
  constructor
  · rintro ⟨hH, hHC⟩
    have hHX := subset_of_isFlat_delete hH.1
    have hvH : v ∉ H := fun h => (hHX h).2 rfl
    have hvcl : v ∉ M.closure H := fun h => hHC ⟨hH.1, h⟩
    have hflat : M.IsFlat H := by
      rw [isFlat_iff_closure_eq]
      have h1 := hH.1.closure
      rw [delete_closure_eq, sdiff_singleton_eq_self hvH] at h1
      exact (sdiff_singleton_eq_self hvcl).symm.trans h1
    refine ⟨isHyperplane_of_natRank hflat ?_, hvH⟩
    have := hyperplane_natRank hH
    rw [hEr, natRank_delete_singleton hHX] at this
    exact this
  · rintro ⟨hH, hvH⟩
    have hHX : H ⊆ M.E \ {v} := fun x hx =>
      ⟨hH.1.subset_ground hx, fun h => hvH (by rw [mem_singleton_iff] at h; exact h ▸ hx)⟩
    have hflat : (M ＼ {v}).IsFlat H := by
      rw [isFlat_iff_closure_eq, delete_closure_eq, sdiff_singleton_eq_self hvH, hH.1.closure,
        sdiff_singleton_eq_self hvH]
    refine ⟨isHyperplane_of_natRank hflat ?_, fun h => hvH (hH.1.closure ▸ h.2)⟩
    rw [hEr, natRank_delete_singleton hHX]
    exact hyperplane_natRank hH

/-- The edges of `G_{P,𝒞}`: if `F ∩ F'` is an indecomposable flat of corank `2` of `P`, then
`r(F ∩ F') = k - 2` and `X ⊄ F ∪ F'`. (The quotient `P / U` is a loopless matroid of rank `2`
in which `F \ U` and `F' \ U` would otherwise be complementary separators.) -/
theorem edge_of_tutteAdjacent (hv : rk M (M.E \ {v}) = rk M M.E) {H K : Set α}
    (hH : IsHyperplane (M ＼ {v}) H) (hK : IsHyperplane (M ＼ {v}) K)
    (hadj : TutteAdjacent (M ＼ {v}) H K) :
    natRank M (H ∩ K) + 2 = natRank M M.E ∧ ¬ (M.E \ {v} ⊆ H ∪ K) := by
  have hEr : natRank (M ＼ {v}) (M ＼ {v}).E = natRank M M.E := by
    rw [delete_ground, natRank_delete_singleton subset_rfl]
    exact natRank_eq_of_rk_eq hv
  obtain ⟨hne, hind, hc⟩ := hadj
  have hHX := subset_of_isFlat_delete hH.1
  have hIX : H ∩ K ⊆ M.E \ {v} := inter_subset_left.trans hHX
  have hcr := (corankTwo_iff_natRank hc.1).1 hc
  have hHr := hyperplane_natRank hH
  have hKr := hyperplane_natRank hK
  refine ⟨by rw [← hEr, ← natRank_delete_singleton hIX]; exact hcr, fun hsub => ?_⟩
  have hHU : H ≠ H ∩ K := by
    intro h
    have : H ⊆ K := h ▸ inter_subset_right
    exact hyperplane_not_subset hH hK hne this
  have hKU : K ≠ H ∩ K := by
    intro h
    have : K ⊆ H := h ▸ inter_subset_left
    exact hyperplane_not_subset hK hH (Ne.symm hne) this
  apply union_ne_ground_of_indecomposable_inter hind hH.1 hK.1 rfl hHU hKU (by omega)
  apply subset_antisymm (union_subset hH.1.subset_ground hK.1.subset_ground)
  simpa using hsub

/-- A hyperplane `G ⊇ U` of `N`, with `U` a flat of corank `2`, is `cl(U + f)` for every
`f ∈ G \ U`. -/
theorem hyperplane_eq_closure_insert {N : Matroid α} [N.Finite] {U G : Set α} {f : α}
    (hU : N.IsFlat U) (hr : natRank N U + 2 = natRank N N.E) (hG : IsHyperplane N G)
    (hUG : U ⊆ G) (hfG : f ∈ G) (hfU : f ∉ U) : N.closure (insert f U) = G := by
  apply flat_eq_of_subset_of_natRank_le (N.isFlat_closure _) hG.1
  · rw [← hG.1.closure]
    exact N.closure_subset_closure (insert_subset hfG hUG)
  · have h1 := N.eRk_insert_eq_add_one (e := f) (X := U)
      ⟨hG.1.subset_ground hfG, by rw [hU.closure]; exact hfU⟩
    rw [← cast_natRank, ← cast_natRank] at h1
    have h2 : natRank N (insert f U) = natRank N U + 1 := by exact_mod_cast h1
    rw [natRank_closure, h2]
    have := hyperplane_natRank hG
    omega

/-- **Converse of `edge_of_tutteAdjacent`** (the paper's "`U` is indecomposable if and only if
`X ⊄ F ∪ F'`"): if `H ≠ K` are hyperplanes of `N` with `r(H ∩ K) = r(N) - 2` and
`E(N) ⊄ H ∪ K`, then `H` and `K` are adjacent in Tutte's sense. If `N / U` had a separation
`A ⊔ B`, both sides would have rank `1`, so `cl(A ∪ U)`, `cl(B ∪ U)` would be the only
hyperplanes through `U` meeting `E - U`, and they would cover `E(N)`. -/
theorem tutteAdjacent_of_not_subset_union {N : Matroid α} [N.Finite] {H K : Set α}
    (hH : IsHyperplane N H) (hK : IsHyperplane N K) (hne : H ≠ K)
    (hr : natRank N (H ∩ K) + 2 = natRank N N.E) (hX : ¬ N.E ⊆ H ∪ K) :
    TutteAdjacent N H K := by
  refine ⟨hne, ⟨flat_inter hH.1 hK.1, ?_⟩, (corankTwo_iff_natRank (flat_inter hH.1 hK.1)).2 hr⟩
  have hUH : H ∩ K ⊆ H := inter_subset_left
  have hUK : H ∩ K ⊆ K := inter_subset_right
  have hHU : (H \ (H ∩ K)).Nonempty := by
    rw [Set.sdiff_self_inter]
    exact not_subset.1 (hyperplane_not_subset hH hK hne)
  have hKU : (K \ (H ∩ K)).Nonempty := by
    rw [Set.sdiff_inter_self_eq_sdiff]
    exact not_subset.1 (hyperplane_not_subset hK hH (Ne.symm hne))
  have hU : N.IsFlat (H ∩ K) := flat_inter hH.1 hK.1
  generalize H ∩ K = U at hr hUH hUK hHU hKU hU ⊢
  have hUE : U ⊆ N.E := hU.subset_ground
  rw [connected_iff_no_natRank_partition]
  rintro ⟨A, B, hA, hB, hd, hu, hrAB⟩
  have hE' : (N ／ U).E = N.E \ U := contract_ground N U
  have hAE : A ⊆ N.E \ U := hE' ▸ (subset_union_left.trans hu.le)
  have hBE : B ⊆ N.E \ U := hE' ▸ (subset_union_right.trans hu.le)
  have h0 := contract_empty_isFlat hU
  have hA1 := natRank_pos_of_empty_isFlat h0 (hE' ▸ hAE) hA
  have hB1 := natRank_pos_of_empty_isFlat h0 (hE' ▸ hBE) hB
  have hEr := natRank_contract_add U (N.E \ U) hUE subset_rfl
  rw [sdiff_union_of_subset hUE, ← hE'] at hEr
  have hAr := natRank_contract_add U A hUE hAE
  have hBr := natRank_contract_add U B hUE hBE
  -- the hyperplanes `cl(A ∪ U)` and `cl(B ∪ U)`
  have hyp : ∀ C : Set α, natRank (N ／ U) C = 1 → C ⊆ N.E \ U →
      IsHyperplane N (N.closure (C ∪ U)) := by
    intro C hC hCE
    apply isHyperplane_of_natRank (N.isFlat_closure _)
    have := natRank_contract_add U C hUE hCE
    rw [natRank_closure]
    omega
  have hAr1 : natRank (N ／ U) A = 1 := by omega
  have hBr1 : natRank (N ／ U) B = 1 := by omega
  have hHA := hyp A hAr1 hAE
  have hHB := hyp B hBr1 hBE
  have hUA : U ⊆ N.closure (A ∪ U) :=
    subset_union_right.trans (N.subset_closure _ (union_subset (hAE.trans sdiff_subset) hUE))
  have hUB : U ⊆ N.closure (B ∪ U) :=
    subset_union_right.trans (N.subset_closure _ (union_subset (hBE.trans sdiff_subset) hUE))
  have hAA : A ⊆ N.closure (A ∪ U) :=
    subset_union_left.trans (N.subset_closure _ (union_subset (hAE.trans sdiff_subset) hUE))
  have hBB : B ⊆ N.closure (B ∪ U) :=
    subset_union_left.trans (N.subset_closure _ (union_subset (hBE.trans sdiff_subset) hUE))
  -- every hyperplane `G ⊇ U` with a point outside `U` is `cl(A ∪ U)` or `cl(B ∪ U)`
  have hcls : ∀ G : Set α, IsHyperplane N G → U ⊆ G → (G \ U).Nonempty →
      G = N.closure (A ∪ U) ∨ G = N.closure (B ∪ U) := by
    rintro G hG hUG ⟨f, hfG, hfU⟩
    have hfE : f ∈ (N ／ U).E := by rw [hE']; exact ⟨hG.1.subset_ground hfG, hfU⟩
    rw [← hu] at hfE
    rcases hfE with hfA | hfB
    · left
      rw [← hyperplane_eq_closure_insert hU hr hG hUG hfG hfU,
        hyperplane_eq_closure_insert hU hr hHA hUA (hAA hfA) hfU]
    · right
      rw [← hyperplane_eq_closure_insert hU hr hG hUG hfG hfU,
        hyperplane_eq_closure_insert hU hr hHB hUB (hBB hfB) hfU]
  have hcover : N.E ⊆ N.closure (A ∪ U) ∪ N.closure (B ∪ U) := by
    intro e he
    by_cases heU : e ∈ U
    · exact Or.inl (hUA heU)
    · have : e ∈ (N ／ U).E := by rw [hE']; exact ⟨he, heU⟩
      rw [← hu] at this
      rcases this with h | h
      · exact Or.inl (hAA h)
      · exact Or.inr (hBB h)
  apply hX
  rcases hcls H hH hUH hHU with h1 | h1 <;>
    rcases hcls K hK hUK hKU with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2]; exact hcover
  · rw [h1, h2, union_comm]; exact hcover
  · exact absurd (h1.trans h2.symm) hne

/-- **The edges of `G_{P,𝒞}`** (both directions): two distinct hyperplanes `H, K` of
`P = M ＼ v` are adjacent in Tutte's sense if and only if `r(H ∩ K) = k - 2` and
`X ⊄ H ∪ K`. -/
theorem edge_iff {M : Matroid α} [M.Finite] {v : α} (hv : rk M (M.E \ {v}) = rk M M.E)
    {H K : Set α} (hH : IsHyperplane (M ＼ {v}) H) (hK : IsHyperplane (M ＼ {v}) K)
    (hne : H ≠ K) :
    TutteAdjacent (M ＼ {v}) H K ↔
      natRank M (H ∩ K) + 2 = natRank M M.E ∧ ¬ (M.E \ {v} ⊆ H ∪ K) := by
  refine ⟨edge_of_tutteAdjacent hv hH hK, fun ⟨hr, hX⟩ => ?_⟩
  have hEr : natRank (M ＼ {v}) (M ＼ {v}).E = natRank M M.E := by
    rw [delete_ground, natRank_delete_singleton subset_rfl]
    exact natRank_eq_of_rk_eq hv
  have hIX : H ∩ K ⊆ M.E \ {v} := inter_subset_left.trans (subset_of_isFlat_delete hH.1)
  apply tutteAdjacent_of_not_subset_union hH hK hne
  · rw [hEr, natRank_delete_singleton hIX]; exact hr
  · rw [delete_ground]; exact hX

/-- A connected matroid in the sense of the paper (`Conn`) is connected in the sense of the
Tutte formalization (`Connected`). -/
theorem connected_of_conn {N : Matroid α} [N.Finite] (hN : Conn N) : Connected N := by
  rw [connected_iff_no_natRank_partition]
  rintro ⟨A, B, hA, hB, hd, hu, hr⟩
  have hAE : A ⊆ N.E := hu ▸ subset_union_left
  have hBA : N.E \ A = B := by
    rw [← hu, union_sdiff_left, hd.symm.sdiff_eq_left]
  have hsep : Sep N A := ⟨hAE, by
    show ((natRank N A : ℕ) : ℤ) + ((natRank N (N.E \ A) : ℕ) : ℤ) = ((natRank N N.E : ℕ) : ℤ)
    rw [hBA]; exact_mod_cast hr⟩
  rcases (conn_iff N).1 hN A hsep with h | h
  · exact hA.ne_empty h
  · rw [h, sdiff_self] at hBA
    exact hB.ne_empty hBA.symm

/-- A connected matroid with at least two elements has no loops, so `∅` is a flat. -/
theorem isFlat_empty_of_conn {N : Matroid α} [N.Finite] (hN : Conn N)
    (h2 : ∀ x ∈ N.E, (N.E \ {x}).Nonempty) : N.IsFlat ∅ := by
  rw [isFlat_iff_closure_eq]
  apply subset_antisymm _ (empty_subset _)
  intro x hx
  have hxE : x ∈ N.E := N.closure_subset_ground _ hx
  have h1 := (conn_rk_facts hN hxE (h2 x hxE)).1
  have h2' : natRank N {x} ≤ natRank N (N.closure ∅) :=
    natRank_mono (singleton_subset_iff.2 hx)
  rw [natRank_closure, natRank_empty] at h2'
  have : rk N {x} = ((natRank N {x} : ℕ) : ℤ) := rfl
  omega

end Tutte

/-! ### Proposition 6.7 -/

/-- **Proposition 6.7.** If `M` and `M ＼ v` are connected and `k ≥ 2`, then `H₁` is
connected. -/
theorem prop67 {M : Matroid α} [M.Finite] {v : α} (hM : Conn M) (hvE : v ∈ M.E)
    (hMd : Conn (M ＼ {v})) (hk : 2 ≤ natRank M M.E) :
    ∀ a b : basesWith M v, Relation.ReflTransGen (H1Adj M v) a b := by
  classical
  intro a b
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBk := natRank_ground_eq hB
  have hne : (M.E \ {v}).Nonempty := by
    obtain ⟨x, hxB, hxv⟩ : ∃ x ∈ B, x ≠ v := by
      by_contra h
      push Not at h
      have : B ⊆ {v} := fun x hx => h x hx
      have := Set.ncard_le_ncard this (finite_singleton v)
      rw [ncard_singleton] at this
      omega
    exact ⟨x, hB.subset_ground hxB, hxv⟩
  obtain ⟨-, hv⟩ := conn_rk_facts hM hvE hne
  set P := M ＼ {v} with hP
  -- `P` is connected and has no loops; its rank is `k`
  have hPE : P.E = M.E \ {v} := by rw [hP, delete_ground]
  have hEr : natRank P P.E = natRank M M.E := by
    rw [hPE, natRank_delete_singleton subset_rfl]
    exact natRank_eq_of_rk_eq hv
  have h2 : ∀ x ∈ P.E, (P.E \ {x}).Nonempty := by
    intro x hx
    obtain ⟨B₀, hB₀⟩ := P.exists_isBase
    have hB₀k := natRank_ground_eq hB₀
    obtain ⟨y, hyB, hyx⟩ : ∃ y ∈ B₀, y ≠ x := by
      by_contra h
      push Not at h
      have : B₀ ⊆ {x} := fun y hy => h y hy
      have := Set.ncard_le_ncard this (finite_singleton x)
      rw [ncard_singleton] at this
      omega
    exact ⟨y, hB₀.subset_ground hyB, hyx⟩
  have hPconn : Connected P := connected_of_conn hMd
  have hP0 : P.IsFlat ∅ := isFlat_empty_of_conn hMd h2
  have hind : Indecomposable P ∅ := ⟨hP0, by rw [contract_empty]; exact hPconn⟩
  have hPne : (∅ : Set α) ≠ P.E := by
    obtain ⟨x, hx⟩ : P.E.Nonempty := by
      rw [hPE]; exact hne
    exact fun h => (h ▸ hx : x ∈ (∅ : Set α))
  have hcut := extCut_modularCut (M := M) hvE
  -- the hyperplanes of the two endpoints
  have hend : ∀ c : basesWith M v,
      IsHyperplane P (M.closure (c.1.1 \ {v})) ∧ M.closure (c.1.1 \ {v}) ∉ extCut M v :=
    fun c => (vertex_iff hv).2 ⟨vtx_isHyperplane c, vtx_notMem_closure c⟩
  obtain ⟨p, hpo, hpt, -, hpoff⟩ := path_theorem P hPconn (extCut M v) hcut ∅ hind hPne
    _ _ (hend a).1 (hend b).1 (empty_subset _) (empty_subset _) (hend a).2 (hend b).2
  -- walk along the path
  have walk : ∀ i : Fin (p.length + 1), ∃ c : basesWith M v,
      M.closure (c.1.1 \ {v}) = p.vertex i ∧ Relation.ReflTransGen (H1Adj M v) a c := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨a, hpo.symm, Relation.ReflTransGen.refl⟩
    | succ i ih =>
      obtain ⟨c, hc, hac⟩ := ih
      have hHi := (vertex_iff hv).1 ⟨p.isHyperplane i.castSucc, hpoff i.castSucc⟩
      have hHj := (vertex_iff hv).1 ⟨p.isHyperplane i.succ, hpoff i.succ⟩
      have hadj := p.adjacent i
      obtain ⟨a', b', ha', hb', hab'⟩ := (lemma65 hvE hHi.1 hHj.1 hHi.2 hHj.2 hadj.1).2
        (edge_of_tutteAdjacent hv (p.isHyperplane _) (p.isHyperplane _) hadj)
      exact ⟨b', hb', (hac.trans (lemma64 hvE hv c a' (hc.trans ha'.symm))).tail hab'⟩
  obtain ⟨c, hc, hac⟩ := walk (Fin.last p.length)
  exact hac.trans (lemma64 hvE hv c b (hc.trans hpt))

end SquareBasis
