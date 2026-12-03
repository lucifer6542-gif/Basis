module

public import SquareBasis.AdjTheorem
public import SquareBasis.Theorem74
public import Mathlib.Tactic.LinearCombination

/-!
# Section 8.2 of the revised paper: invertible column scaling

Let `Q, Q'` be real `k × n` matrices with `𝓑(Q) = 𝓑(Q') = 𝓑` (`Setup Q Q' M`), with
`ε_I = sgn (p_I(Q') / p_I(Q))` and `η_I = log |p_I(Q') / p_I(Q)|`.

* `three_term` / `gp3` — the three-term Grassmann–Plücker relation: there are signs
  `σ₁, σ₂, σ₃ ∈ {±1}`, depending only on `S, a, b, i, j`, with
  `σ₁ p_{S+a+b} p_{S+i+j} + σ₂ p_{S+a+i} p_{S+b+j} + σ₃ p_{S+a+j} p_{S+b+i} = 0` for every
  real `k × n` matrix.
* `lemma84` — **Lemma 8.4**: if `|p_I(Q')| = |p_I(Q)|` for all `I ∈ 𝓑`, then
  `∏_I ε_I^{u_I} = 1` for every `u ∈ ker_ℤ A_M`. The proof checks this on adjacent squares
  with the three-term relation, and uses that the adjacent squares generate `ker_ℤ A_M`
  (Theorem 1.2, `span_adjSquares`).
* `thm85a`, `thm85b` — **Theorem 8.5**: for a set `R` of squares that spans `ker_ℝ A_M`,
  (a) `Q' = GQD` with `D` invertible diagonal iff `zᵀη = 0` for all `z ∈ R`;
  (b) `Q' = GQD` with `D` positive diagonal iff `ε` is constant and `zᵀη = 0` for all `z ∈ R`.
* `cor86a`, `cor86b` — **Corollary 8.6**: the same with `|cr_z(Q')| = |cr_z(Q)|` for a set `R`
  of adjacent squares that spans `ker_ℝ A_M`; `absCr_square` identifies `absCr Q z` with
  `|cr_z(Q)|`.
* `absCr_degenerate` — for a degenerate adjacent square (`S+a+b` or `S+i+j` not a basis),
  `|cr_z(Q)| = 1` for every `Q` with `𝓑(Q) = 𝓑`.

"`R` spans `ker_ℝ A_M`" is expressed, as in `thm74b_of_span`, by: some nonzero multiple of
every `u ∈ ker_ℤ A_M` lies in the `ℤ`-span of `R`.
-/

@[expose] public section

namespace SquareBasis

open Matrix Matroid Set Module

variable {k n : ℕ}

/-! ### The three-term Grassmann–Plücker relation -/

/-- The three-term relation for an alternating form in two free slots, on a space of
dimension equal to the number of slots. -/
theorem three_term {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hdim : finrank ℝ V = Fintype.card ι)
    (D : V [⋀^ι]→ₗ[ℝ] ℝ) (v0 : ι → V) {p q : ι} (hpq : p ≠ q) (a b i j : V) :
    D (Function.update (Function.update v0 p a) q b) *
        D (Function.update (Function.update v0 p i) q j) -
      D (Function.update (Function.update v0 p a) q i) *
        D (Function.update (Function.update v0 p b) q j) +
      D (Function.update (Function.update v0 p a) q j) *
        D (Function.update (Function.update v0 p b) q i) = 0 := by
  classical
  set W : V → V → ℝ := fun x y => D (Function.update (Function.update v0 p x) q y) with hWdef
  have hW' : ∀ x y, W x y = D (Function.update (Function.update v0 q y) p x) := by
    intro x y
    simp only [hWdef]
    rw [Function.update_comm hpq]
  let L2 : V → V →ₗ[ℝ] ℝ := fun x =>
    { toFun := fun y => W x y
      map_add' := fun y y' => D.map_update_add _ q y y'
      map_smul' := fun c y => by
        rw [RingHom.id_apply]
        exact D.map_update_smul (Function.update v0 p x) q c y }
  let L1 : V → V →ₗ[ℝ] ℝ := fun y =>
    { toFun := fun x => W x y
      map_add' := fun x x' => by
        simp only [hW']
        exact D.map_update_add _ p x x'
      map_smul' := fun c x => by
        rw [RingHom.id_apply, hW', hW']
        exact D.map_update_smul (Function.update v0 q y) p c x }
  have hL2 : ∀ x y, L2 x y = W x y := fun _ _ => rfl
  have hL1 : ∀ x y, L1 y x = W x y := fun _ _ => rfl
  have hdiag : ∀ x, W x x = 0 := by
    intro x
    apply D.map_eq_zero_of_eq _ (i := p) (j := q) _ hpq
    rw [Function.update_of_ne hpq, Function.update_self, Function.update_self]
  have hanti : ∀ x y, W y x = - W x y := by
    intro x y
    have e1 : W (x + y) (x + y) = W x (x + y) + W y (x + y) := by
      rw [← hL1, ← hL1, ← hL1, map_add]
    have e2 : W x (x + y) = W x x + W x y := by rw [← hL2, ← hL2, ← hL2, map_add]
    have e3 : W y (x + y) = W y x + W y y := by rw [← hL2, ← hL2, ← hL2, map_add]
    have := hdiag (x + y)
    rw [e1, e2, e3, hdiag, hdiag] at this
    linarith
  have hv0l : ∀ c, c ≠ p → c ≠ q → ∀ y, W (v0 c) y = 0 := by
    intro c hcp hcq y
    apply D.map_eq_zero_of_eq _ (i := c) (j := p) _ hcp
    rw [Function.update_of_ne hcq, Function.update_of_ne hcp, Function.update_of_ne hpq,
      Function.update_self]
  have hv0r : ∀ c, c ≠ p → c ≠ q → ∀ x, W x (v0 c) = 0 := by
    intro c hcp hcq x
    apply D.map_eq_zero_of_eq _ (i := c) (j := q) _ hcq
    rw [Function.update_of_ne hcq, Function.update_of_ne hcp, Function.update_self]
  -- the linear form `F(x) = W(a,b) W(x,j) - W(b,j) W(a,x) + W(a,j) W(b,x)`
  let F : V →ₗ[ℝ] ℝ := W a b • L1 j - W b j • L2 a + W a j • L2 b
  have hF : ∀ x, F x = W a b * W x j - W b j * W a x + W a j * W b x := fun x => rfl
  suffices hFi : F i = 0 by
    rw [hF] at hFi
    show W a b * W i j - W a i * W b j + W a j * W b i = 0
    linarith
  set T : Set V := {a, b, j} ∪ range (fun c : {c : ι // c ≠ p ∧ c ≠ q} => v0 c.1) with hT
  have hFT : T ⊆ LinearMap.ker F := by
    rintro x (hx | ⟨c, rfl⟩)
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rw [SetLike.mem_coe, LinearMap.mem_ker, hF]
      rcases hx with rfl | rfl | rfl
      · rw [hdiag, hanti x b]; ring
      · rw [hdiag]; ring
      · rw [hdiag]; ring
    · rw [SetLike.mem_coe, LinearMap.mem_ker, hF, hv0l _ c.2.1 c.2.2, hv0r _ c.2.1 c.2.2,
        hv0r _ c.2.1 c.2.2]
      ring
  by_cases hTtop : Submodule.span ℝ T = ⊤
  · have : i ∈ LinearMap.ker F := by
      have h := Submodule.span_le.2 hFT
      rw [hTtop] at h
      exact h Submodule.mem_top
    exact this
  · -- otherwise all of `S + a, b, j` lie in a proper subspace, so `W(a,b) = W(a,j) = W(b,j) = 0`
    have hzero : ∀ x y, x ∈ T → y ∈ T → W x y = 0 := by
      intro x y hx hy
      apply D.map_linearDependent
      intro hli
      apply hTtop
      have hrange : range (Function.update (Function.update v0 p x) q y) ⊆
          Submodule.span ℝ T := by
        rintro _ ⟨c, rfl⟩
        by_cases hcq : c = q
        · subst hcq
          rw [Function.update_self]
          exact Submodule.subset_span hy
        · rw [Function.update_of_ne hcq]
          by_cases hcp : c = p
          · subst hcp
            rw [Function.update_self]
            exact Submodule.subset_span hx
          · rw [Function.update_of_ne hcp]
            exact Submodule.subset_span (Or.inr ⟨⟨c, hcp, hcq⟩, rfl⟩)
      have h1 := finrank_span_eq_card hli
      have h2 : Submodule.span ℝ (range (Function.update (Function.update v0 p x) q y)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [h1, hdim])
      rw [eq_top_iff, ← h2]
      exact Submodule.span_le.2 hrange
    have ha : a ∈ T := Or.inl (mem_insert _ _)
    have hb : b ∈ T := Or.inl (mem_insert_of_mem _ (mem_insert _ _))
    have hj : j ∈ T := Or.inl (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))
    rw [hF, hzero a b ha hb, hzero b j hb hj, hzero a j ha hj]
    ring

/-- A minor with an injective column map is `±` a Plücker coordinate, with a sign that does not
depend on `Q`. -/
theorem minorF_eq_of_injective {f : Fin k → Fin n} (hf : Function.Injective f) :
    ∃ e : ℝ, |e| = 1 ∧ ∀ Q : Matrix (Fin k) (Fin n) ℝ,
      minorF Q f = e * pl Q (Finset.univ.image f) := by
  classical
  set I : Finset (Fin n) := Finset.univ.image f
  have hI : I.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ c, f c ∈ I := fun c => Finset.mem_image_of_mem f (Finset.mem_univ c)
  let π₀ : Fin k → Fin k := fun c => (I.orderIsoOfFin hI).symm ⟨f c, hmem c⟩
  have hπ₀ : ∀ c, I.orderEmbOfFin hI (π₀ c) = f c := by
    intro c
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [π₀]
  have hinj : Function.Injective π₀ := by
    intro a b h
    apply hf
    rw [← hπ₀ a, ← hπ₀ b, h]
  let π : Equiv.Perm (Fin k) := Equiv.ofBijective π₀ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨(Equiv.Perm.sign π : ℝ), ?_, fun Q => ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  · have : Q.submatrix id f = (Q.submatrix id (I.orderEmbOfFin hI)).submatrix id π := by
      ext r c
      simp [π, hπ₀]
    rw [minorF, this, det_permute', pl, dite_eq_left hI]
    rfl

/-- `p_I(Q) = det` of the rows `Qᵀ (f c)`. -/
theorem minorF_eq_detRow (Q : Matrix (Fin k) (Fin n) ℝ) (f : Fin k → Fin n) :
    minorF Q f = Matrix.detRowAlternating (fun c => Qᵀ (f c)) := by
  rw [minorF, ← Matrix.det_transpose]
  rfl

theorem update_snoc_snoc {β : Type*} {m : ℕ} (s : Fin m → β) (a0 b0 x y : β) :
    Function.update (Function.update
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) s a0) b0)
        (Fin.last m).castSucc x) (Fin.last (m + 1)) y =
      Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) s x) y := by
  rw [← Fin.snoc_update, Fin.update_snoc_last, Fin.update_snoc_last]

theorem minorF_snoc {m : ℕ} (Q : Matrix (Fin (m + 2)) (Fin n) ℝ) (s : Fin m → Fin n)
    (a0 x y : Fin n) :
    minorF Q (Fin.snoc (α := fun _ => Fin n) (Fin.snoc (α := fun _ => Fin n) s x) y) =
      Matrix.detRowAlternating (Function.update (Function.update
        (fun c => Qᵀ (Fin.snoc (α := fun _ => Fin n) (Fin.snoc (α := fun _ => Fin n) s a0) a0 c))
          (Fin.last m).castSucc (Qᵀ x)) (Fin.last (m + 1)) (Qᵀ y)) := by
  classical
  rw [minorF_eq_detRow, ← update_snoc_snoc s a0 a0 x y]
  congr 1
  funext c
  simp only [Function.update_apply]
  split_ifs <;> rfl

/-- **The three-term Grassmann–Plücker relation.** For a `(k-2)`-set `S` and distinct
`a, b, i, j ∉ S` there are signs `σ₁, σ₂, σ₃ ∈ {±1}` such that every real `k × n` matrix
satisfies `σ₁ p_{S+a+b} p_{S+i+j} + σ₂ p_{S+a+i} p_{S+b+j} + σ₃ p_{S+a+j} p_{S+b+i} = 0`. -/
theorem gp3 (S : Finset (Fin n)) (hS : S.card + 2 = k) {a b i j : Fin n}
    (hab : a ≠ b) (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) (hij : i ≠ j)
    (haS : a ∉ S) (hbS : b ∉ S) (hiS : i ∉ S) (hjS : j ∉ S) :
    ∃ σ₁ σ₂ σ₃ : ℝ, |σ₁| = 1 ∧ |σ₂| = 1 ∧ |σ₃| = 1 ∧ ∀ Q : Matrix (Fin k) (Fin n) ℝ,
      σ₁ * (pl Q (insert a (insert b S)) * pl Q (insert i (insert j S))) +
        σ₂ * (pl Q (insert a (insert i S)) * pl Q (insert b (insert j S))) +
        σ₃ * (pl Q (insert a (insert j S)) * pl Q (insert b (insert i S))) = 0 := by
  classical
  subst hS
  set m := S.card with hm
  let s : Fin m → Fin n := S.orderEmbOfFin rfl
  have hs : Function.Injective s := (S.orderEmbOfFin rfl).injective
  have hsS : ∀ c, s c ∈ S := S.orderEmbOfFin_mem rfl
  have hSs : ∀ t ∈ S, ∃ c, s c = t := by
    intro t ht
    rw [← Finset.mem_coe, ← S.range_orderEmbOfFin rfl] at ht
    exact ht
  let g : Fin n → Fin n → Fin (m + 2) → Fin n := fun x y =>
    Fin.snoc (α := fun _ => Fin n) (Fin.snoc (α := fun _ => Fin n) s x) y
  have hg_inj : ∀ x y, x ∉ S → y ∉ S → x ≠ y → Function.Injective (g x y) := by
    intro x y hx hy hxy
    apply Fin.snoc_injective_of_injective
    · apply Fin.snoc_injective_of_injective hs
      rintro ⟨c, hc⟩
      exact hx (hc ▸ hsS c)
    · rintro ⟨c, hc⟩
      induction c using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last] at hc
        exact hxy hc
      | cast c =>
        simp only [Fin.snoc_castSucc] at hc
        exact hy (hc ▸ hsS c)
  have hg_img : ∀ x y, Finset.univ.image (g x y) = insert x (insert y S) := by
    intro x y
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨c, rfl⟩
      induction c using Fin.lastCases with
      | last => right; left; simp [g]
      | cast c =>
        induction c using Fin.lastCases with
        | last => left; simp [g]
        | cast c => right; right; simp only [g, Fin.snoc_castSucc]; exact hsS c
    · rintro (rfl | rfl | ht)
      · exact ⟨(Fin.last m).castSucc, by simp [g]⟩
      · exact ⟨Fin.last (m + 1), by simp [g]⟩
      · obtain ⟨c, rfl⟩ := hSs t ht
        exact ⟨c.castSucc.castSucc, by simp [g]⟩
  have hsgn : ∀ x y, x ∉ S → y ∉ S → x ≠ y → ∃ e : ℝ, |e| = 1 ∧
      ∀ Q : Matrix (Fin (m + 2)) (Fin n) ℝ, minorF Q (g x y) = e * pl Q (insert x (insert y S)) := by
    intro x y hx hy hxy
    obtain ⟨e, he, hQ⟩ := minorF_eq_of_injective (hg_inj x y hx hy hxy)
    exact ⟨e, he, fun Q => by rw [hQ, hg_img]⟩
  obtain ⟨e₁, he₁, h₁⟩ := hsgn a b haS hbS hab
  obtain ⟨e₂, he₂, h₂⟩ := hsgn i j hiS hjS hij
  obtain ⟨e₃, he₃, h₃⟩ := hsgn a i haS hiS hai
  obtain ⟨e₄, he₄, h₄⟩ := hsgn b j hbS hjS hbj
  obtain ⟨e₅, he₅, h₅⟩ := hsgn a j haS hjS haj
  obtain ⟨e₆, he₆, h₆⟩ := hsgn b i hbS hiS hbi
  refine ⟨e₁ * e₂, -(e₃ * e₄), e₅ * e₆, by rw [abs_mul, he₁, he₂, one_mul],
    by rw [abs_neg, abs_mul, he₃, he₄, one_mul], by rw [abs_mul, he₅, he₆, one_mul], fun Q => ?_⟩
  have key := three_term (V := Fin (m + 2) → ℝ) (ι := Fin (m + 2)) (by simp)
    Matrix.detRowAlternating
    (fun c => Qᵀ (Fin.snoc (α := fun _ => Fin n) (Fin.snoc (α := fun _ => Fin n) s a) a c))
    (p := (Fin.last m).castSucc) (q := Fin.last (m + 1)) (Fin.castSucc_lt_last _).ne
    (Qᵀ a) (Qᵀ b) (Qᵀ i) (Qᵀ j)
  rw [← minorF_snoc Q s a a b, ← minorF_snoc Q s a i j, ← minorF_snoc Q s a a i,
    ← minorF_snoc Q s a b j, ← minorF_snoc Q s a a j, ← minorF_snoc Q s a b i] at key
  have k₁ := h₁ Q
  have k₂ := h₂ Q
  have k₃ := h₃ Q
  have k₄ := h₄ Q
  have k₅ := h₅ Q
  have k₆ := h₆ Q
  simp only [g] at k₁ k₂ k₃ k₄ k₅ k₆
  rw [k₁, k₂, k₃, k₄, k₅, k₆] at key
  linear_combination key

/-! ### Lemma 8.4 -/

/-- The sign argument of Lemma 8.4: if `x + y + w = 0` and `x' + y' + w' = 0` with
`|x'| = |x|`, `|y'| = |y|`, `|w'| = |w|` and `y, w ≠ 0`, then `y'/y = w'/w`. -/
theorem sign_core {x y w x' y' w' : ℝ} (h : x + y + w = 0) (h' : x' + y' + w' = 0)
    (hx : |x'| = |x|) (hy : |y'| = |y|) (hw : |w'| = |w|) (hy0 : y ≠ 0) (hw0 : w ≠ 0) :
    y' * w = w' * y := by
  rcases abs_eq_abs.1 hx with rfl | rfl <;> rcases abs_eq_abs.1 hy with rfl | rfl <;>
    rcases abs_eq_abs.1 hw with rfl | rfl
  all_goals first
    | ring1
    | (exfalso; exact hw0 (by linarith))
    | (exfalso; exact hy0 (by linarith))

variable {Q Q' : Matrix (Fin k) (Fin n) ℝ} {M : Matroid (Fin n)}

open scoped Classical in
/-- The data of an adjacent square: `B = S + a`, `B' = S + b`. -/
theorem adjSquare_data {i : Fin n} {B B' : Set (Fin n)} (h₁ : M.IsBase (insert i B))
    (h₃ : M.IsBase (insert i B')) (hiB : i ∉ B) (hiB' : i ∉ B')
    (hc : (B \ B').encard = 1) :
    ∃ a b : Fin n, a ≠ b ∧ a ∉ B ∩ B' ∧ b ∉ B ∩ B' ∧ B = insert a (B ∩ B') ∧
      B' = insert b (B ∩ B') := by
  obtain ⟨a, ha⟩ := Set.encard_eq_one.1 hc
  have hc' : (B' \ B).encard = 1 := by
    rw [← encard_sdiff_comm (toFinite B) (toFinite B')
      (ncard_eq_of_isBase_insert h₁ h₃ hiB hiB' (toFinite _) (toFinite _))]
    exact hc
  obtain ⟨b, hb⟩ := Set.encard_eq_one.1 hc'
  have haB : a ∈ B := (ha.symm ▸ mem_singleton a : a ∈ B \ B').1
  have haB' : a ∉ B' := (ha.symm ▸ mem_singleton a : a ∈ B \ B').2
  have hbB' : b ∈ B' := (hb.symm ▸ mem_singleton b : b ∈ B' \ B).1
  have hbB : b ∉ B := (hb.symm ▸ mem_singleton b : b ∈ B' \ B).2
  refine ⟨a, b, fun h => hbB (h ▸ haB), fun h => haB' h.2, fun h => hbB h.1, ?_, ?_⟩
  · ext x
    simp only [mem_insert_iff, mem_inter_iff]
    constructor
    · intro hx
      by_cases hx' : x ∈ B'
      · exact Or.inr ⟨hx, hx'⟩
      · left
        have : x ∈ B \ B' := ⟨hx, hx'⟩
        rw [ha] at this
        exact this
    · rintro (rfl | ⟨hx, -⟩)
      · exact haB
      · exact hx
  · ext x
    simp only [mem_insert_iff, mem_inter_iff]
    constructor
    · intro hx
      by_cases hx' : x ∈ B
      · exact Or.inr ⟨hx', hx⟩
      · left
        have : x ∈ B' \ B := ⟨hx, hx'⟩
        rw [hb] at this
        exact this
    · rintro (rfl | ⟨-, hx⟩)
      · exact hbB'
      · exact hx

open scoped Classical in
theorem bset_eq_insert {B : Bases M} {x y : Fin n} {S : Set (Fin n)} [Fintype S]
    (h : B.1 = insert x (insert y S)) : bset B = insert x (insert y S.toFinset) := by
  apply Finset.coe_injective
  rw [coe_bset, h]
  simp

/-- The ratios of an adjacent square multiply as `r(S+a+i) r(S+b+j) = r(S+a+j) r(S+b+i)` when
`|p_I(Q')| = |p_I(Q)|` for all `k`-sets `I`. -/
theorem ratio_adj (hS : Setup Q Q' M)
    (habs : ∀ I : Finset (Fin n), I.card = k → |pl Q' I| = |pl Q I|)
    {i j : Fin n} {B B' : Set (Fin n)} (h₁ : M.IsBase (insert i B)) (h₂ : M.IsBase (insert j B))
    (h₃ : M.IsBase (insert i B')) (h₄ : M.IsBase (insert j B')) (hij : i ≠ j) (hiB : i ∉ B)
    (hjB : j ∉ B) (hiB' : i ∉ B') (hjB' : j ∉ B') (hc : (B \ B').encard = 1) :
    ratio Q Q' (⟨_, h₁⟩ : Bases M) * ratio Q Q' (⟨_, h₄⟩ : Bases M) =
      ratio Q Q' (⟨_, h₂⟩ : Bases M) * ratio Q Q' (⟨_, h₃⟩ : Bases M) := by
  classical
  obtain ⟨a, b, hab, haS, hbS, hB, hB'⟩ := adjSquare_data h₁ h₃ hiB hiB' hc
  set S := B ∩ B' with hSdef
  have hai : a ≠ i := fun h => hiB (h ▸ (hB ▸ mem_insert a S))
  have haj : a ≠ j := fun h => hjB (h ▸ (hB ▸ mem_insert a S))
  have hbi : b ≠ i := fun h => hiB' (h ▸ (hB' ▸ mem_insert b S))
  have hbj : b ≠ j := fun h => hjB' (h ▸ (hB' ▸ mem_insert b S))
  have hiS : i ∉ S.toFinset := fun h => hiB (Set.mem_toFinset.1 h).1
  have hjS : j ∉ S.toFinset := fun h => hjB (Set.mem_toFinset.1 h).1
  have haS' : a ∉ S.toFinset := by simpa using haS
  have hbS' : b ∉ S.toFinset := by simpa using hbS
  -- the four bases
  have hins : ∀ {x y : Fin n} {C : Set (Fin n)}, C = insert x S →
      insert y C = insert x (insert y S) := by
    intro x y C hC
    ext t
    have := Set.ext_iff.1 hC t
    simp only [mem_insert_iff] at this ⊢
    tauto
  have e₁ : bset (⟨_, h₁⟩ : Bases M) = insert a (insert i S.toFinset) := bset_eq_insert (hins hB)
  have e₂ : bset (⟨_, h₂⟩ : Bases M) = insert a (insert j S.toFinset) := bset_eq_insert (hins hB)
  have e₃ : bset (⟨_, h₃⟩ : Bases M) = insert b (insert i S.toFinset) := bset_eq_insert (hins hB')
  have e₄ : bset (⟨_, h₄⟩ : Bases M) = insert b (insert j S.toFinset) := bset_eq_insert (hins hB')
  have hk : S.toFinset.card + 2 = k := by
    have := (hS.base_facts (⟨_, h₁⟩ : Bases M)).1
    rw [e₁, Finset.card_insert_of_notMem (by simp [hai, haS']),
      Finset.card_insert_of_notMem hiS] at this
    omega
  obtain ⟨σ₁, σ₂, σ₃, hσ₁, hσ₂, hσ₃, hgp⟩ := gp3 S.toFinset hk hab hai haj hbi hbj hij haS' hbS'
    hiS hjS
  set P : Matrix (Fin k) (Fin n) ℝ → Fin n → Fin n → ℝ := fun R x y =>
    pl R (insert x (insert y S.toFinset)) with hP
  have hcard : ∀ {x y : Fin n}, x ≠ y → x ∉ S.toFinset → y ∉ S.toFinset →
      (insert x (insert y S.toFinset)).card = k := by
    intro x y hxy hx hy
    rw [Finset.card_insert_of_notMem (by simp [hxy, hx]), Finset.card_insert_of_notMem hy]
    omega
  have habsP : ∀ {x y : Fin n}, x ≠ y → x ∉ S.toFinset → y ∉ S.toFinset →
      |P Q' x y| = |P Q x y| := fun hxy hx hy => habs _ (hcard hxy hx hy)
  have hb₁ := (hS.base_facts (⟨_, h₁⟩ : Bases M)).2.1
  have hb₂ := (hS.base_facts (⟨_, h₂⟩ : Bases M)).2.1
  have hb₃ := (hS.base_facts (⟨_, h₃⟩ : Bases M)).2.1
  have hb₄ := (hS.base_facts (⟨_, h₄⟩ : Bases M)).2.1
  rw [e₁] at hb₁
  rw [e₂] at hb₂
  rw [e₃] at hb₃
  rw [e₄] at hb₄
  have hσ₂0 : σ₂ ≠ 0 := by intro h; rw [h, abs_zero] at hσ₂; exact zero_ne_one hσ₂
  have hσ₃0 : σ₃ ≠ 0 := by intro h; rw [h, abs_zero] at hσ₃; exact zero_ne_one hσ₃
  have core := sign_core (hgp Q) (hgp Q')
    (by rw [abs_mul, abs_mul, abs_mul, abs_mul, habsP hab haS' hbS', habsP hij hiS hjS])
    (by rw [abs_mul, abs_mul, abs_mul, abs_mul, habsP hai haS' hiS, habsP hbj hbS' hjS])
    (by rw [abs_mul, abs_mul, abs_mul, abs_mul, habsP haj haS' hjS, habsP hbi hbS' hiS])
    (mul_ne_zero hσ₂0 (mul_ne_zero hb₁ hb₄)) (mul_ne_zero hσ₃0 (mul_ne_zero hb₂ hb₃))
  have core' : pl Q' (insert a (insert i S.toFinset)) * pl Q' (insert b (insert j S.toFinset)) *
      (pl Q (insert a (insert j S.toFinset)) * pl Q (insert b (insert i S.toFinset))) =
      pl Q' (insert a (insert j S.toFinset)) * pl Q' (insert b (insert i S.toFinset)) *
      (pl Q (insert a (insert i S.toFinset)) * pl Q (insert b (insert j S.toFinset))) := by
    have h23 : σ₂ * σ₃ ≠ 0 := mul_ne_zero hσ₂0 hσ₃0
    apply mul_left_cancel₀ h23
    linear_combination core
  simp only [ratio, e₁, e₂, e₃, e₄]
  field_simp
  linear_combination core'

/-- Lemma 8.4 for `k ≥ 1`. -/
theorem lemma84_pos [M.RankPos] (hS : Setup Q Q' M)
    (habs : ∀ B : Bases M, |pl Q' (bset B)| = |pl Q (bset B)|) :
    ∀ u ∈ LinearMap.ker (incidence M), u.prod (fun B c => eps Q Q' B ^ c) = 1 := by
  classical
  have heps0 : ∀ B : Bases M, eps Q Q' B ≠ 0 := fun B => sgn_ne_zero (hS.base_facts B).2.2.2
  let u : Bases M → ℝˣ := fun B => Units.mk0 (eps Q Q' B) (heps0 B)
  have habs' : ∀ I : Finset (Fin n), I.card = k → |pl Q' I| = |pl Q I| := by
    intro I hI
    by_cases h : pl Q I = 0
    · have : pl Q' I = 0 := by
        by_contra h'
        exact (hS.same I).2 h' h
      rw [h, this]
    · obtain ⟨B, hB⟩ := hS.isBase_of_pl hI h
      rw [← hB]
      exact habs B
  have hsq : ∀ z ∈ {z : Bases M →₀ ℤ | IsAdjSquare M z},
      Finsupp.linearCombination ℤ (fun B => Additive.ofMul (u B)) z = 0 := by
    rintro z ⟨i, j, B, B', h₁, h₂, h₃, h₄, hij, -, hiB, hjB, hiB', hjB', hc, rfl⟩
    have hr := ratio_adj hS habs' h₁ h₂ h₃ h₄ hij hiB hjB hiB' hjB' hc
    have he : eps Q Q' (⟨_, h₁⟩ : Bases M) * eps Q Q' (⟨_, h₄⟩ : Bases M) =
        eps Q Q' (⟨_, h₂⟩ : Bases M) * eps Q Q' (⟨_, h₃⟩ : Bases M) := by
      simp only [eps]
      rw [← sgn_mul, ← sgn_mul, hr]
    apply Additive.toMul.injective
    apply Units.ext
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, toMul_add,
      toMul_sub, toMul_ofMul, toMul_zero, Units.val_mul, Units.val_div_eq_div_val, Units.val_one,
      u, Units.val_mk0]
    have h1 := heps0 (⟨_, h₁⟩ : Bases M)
    have h2 := heps0 (⟨_, h₂⟩ : Bases M)
    have h3 := heps0 (⟨_, h₃⟩ : Bases M)
    have h4 := heps0 (⟨_, h₄⟩ : Bases M)
    field_simp
    linear_combination he
  have hker := forall_ker_of_span (span_adjSquares M) (fun B => Additive.ofMul (u B)) hsq
  intro w hw
  have := lc_units u w
  rw [hker w hw, toMul_zero, Units.val_one] at this
  simpa [u] using this.symm

/-! ### Theorem 8.5 -/

/-- Theorem 8.5(a) for `k ≥ 1`. -/
theorem thm85a_pos [M.RankPos] (hS : Setup Q Q' M) {R : Set (Bases M →₀ ℤ)}
    (hRsq : ∀ z ∈ R, IsSquare M z)
    (hR : ∀ u ∈ LinearMap.ker (incidence M), ∃ m : ℤ, m ≠ 0 ∧ m • u ∈ Submodule.span ℤ R) :
    (∃ (G : Matrix (Fin k) (Fin k) ℝ) (μ : Fin n → ℝ), G.det ≠ 0 ∧ (∀ i, μ i ≠ 0) ∧
        Q' = G * Q * diagonal μ) ↔
      ∀ z ∈ R, z.sum (fun B c => (c : ℝ) * eta Q Q' B) = 0 := by
  classical
  -- a square basis `R₀` (Theorem 1.2)
  obtain ⟨R₀, hR₀sq, hR₀li, hR₀⟩ := adjacent_square_basis_theorem_paper M
  have hR₀sq' : ∀ z ∈ R₀, IsSquare M z := fun z hz => (hR₀sq z hz).isSquare
  have h74 := thm74a hS hR₀sq' hR₀li hR₀
  constructor
  · intro h z hz
    have h0 := h74.1 h
    have hker := forall_ker_of_span hR₀ (eta Q Q') (fun w hw => by
      rw [Finsupp.linearCombination_apply]
      simpa [zsmul_eq_mul] using (h0 w hw).2)
    have := hker z (hRsq z hz).mem_ker
    rw [Finsupp.linearCombination_apply] at this
    simpa [zsmul_eq_mul] using this
  · intro h
    have heta := eta_ker_of_rat_span hR h
    -- `η = A_Mᵀ x`
    obtain ⟨x, τ, hx⟩ := orth_ker M (eta Q Q') heta
    obtain ⟨B₀, hB₀⟩ := M.exists_isBase
    have hk : ((bset (⟨B₀, hB₀⟩ : Bases M)).card : ℝ) ≠ 0 := by
      have := (hS.base_facts (⟨B₀, hB₀⟩ : Bases M)).1
      have hpos : 0 < (bset (⟨B₀, hB₀⟩ : Bases M)).card := by
        rw [Finset.card_pos]
        obtain ⟨b, hb⟩ := hB₀.nonempty
        exact ⟨b, by simp [bset, hb]⟩
      exact_mod_cast hpos.ne'
    set kk : ℝ := ((bset (⟨B₀, hB₀⟩ : Bases M)).card : ℝ) with hkk
    set x' : Fin n → ℝ := fun t => x t + τ / kk with hx'
    have hcardB : ∀ B : Bases M, ((bset B).card : ℝ) = kk := by
      intro B
      rw [hkk, (hS.base_facts B).1, (hS.base_facts (⟨B₀, hB₀⟩ : Bases M)).1]
    have hx'B : ∀ B : Bases M, eta Q Q' B = ∑ t ∈ bset B, x' t := by
      intro B
      rw [hx B, filter_ground_eq_bset, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hcardB B]
      field_simp
      ring
    -- `Q₁ = Q diag(e^{x'})`
    set Q₁ := Q * diagonal (fun t => Real.exp (x' t)) with hQ₁
    have hpl₁ : ∀ I : Finset (Fin n), pl Q₁ I = (∏ t ∈ I, Real.exp (x' t)) * pl Q I := by
      intro I
      have := pl_scale 1 Q (fun t => Real.exp (x' t)) I
      rwa [Matrix.one_mul, det_one, one_mul] at this
    have hprodpos : ∀ I : Finset (Fin n), 0 < ∏ t ∈ I, Real.exp (x' t) :=
      fun I => Finset.prod_pos (fun t _ => Real.exp_pos _)
    have hS₁ : Setup Q₁ Q' M := by
      refine ⟨fun I => ?_, fun I => ?_⟩
      · rw [hS.bases I, hpl₁, mul_ne_zero_iff, and_iff_right (hprodpos I).ne']
      · rw [hpl₁, mul_ne_zero_iff, and_iff_right (hprodpos I).ne']
        exact hS.same I
    have hratio : ∀ B : Bases M, ratio Q₁ Q' B = ratio Q Q' B / ∏ t ∈ bset B, Real.exp (x' t) := by
      intro B
      simp only [ratio, hpl₁]
      have := (hS.base_facts B).2.1
      have := (hprodpos (bset B)).ne'
      field_simp
    have hepsEq : ∀ B : Bases M, eps Q₁ Q' B = eps Q Q' B := by
      intro B
      simp only [eps, hratio]
      rw [div_eq_mul_inv, sgn_mul, sgn_pos (inv_pos.2 (hprodpos _)), mul_one]
    have habs : ∀ B : Bases M, |pl Q' (bset B)| = |pl Q₁ (bset B)| := by
      intro B
      have hr := ratio_eq_eps_exp hS B
      have hpq := (hS.base_facts B).2.1
      have e1 : pl Q' (bset B) = ratio Q Q' B * pl Q (bset B) := by
        simp only [ratio]; field_simp
      rw [e1, hpl₁, abs_mul, abs_mul, hr, abs_mul, hx'B B, Real.exp_sum,
        abs_of_pos (hprodpos _)]
      have : |eps Q Q' B| = 1 := by
        rcases sgn_eq_or (hS.base_facts B).2.2.2 with h | h <;> simp [eps, h]
      rw [this, one_mul]
    have hsign := lemma84_pos hS₁ habs
    refine h74.2 (fun z hz => ⟨?_, ?_⟩)
    · have := hsign z (hR₀ ▸ Submodule.subset_span hz)
      simpa [hepsEq] using this
    · have := heta z (hR₀ ▸ Submodule.subset_span hz)
      rw [Finsupp.linearCombination_apply] at this
      simpa [zsmul_eq_mul] using this

/-- Theorem 8.5(b) for `k ≥ 1`. -/
theorem thm85b_pos [M.RankPos] (hS : Setup Q Q' M) {R : Set (Bases M →₀ ℤ)}
    (hRsq : ∀ z ∈ R, IsSquare M z)
    (hR : ∀ u ∈ LinearMap.ker (incidence M), ∃ m : ℤ, m ≠ 0 ∧ m • u ∈ Submodule.span ℤ R) :
    (∃ (G : Matrix (Fin k) (Fin k) ℝ) (μ : Fin n → ℝ), G.det ≠ 0 ∧ (∀ i, 0 < μ i) ∧
        Q' = G * Q * diagonal μ) ↔
      (∃ e : ℝ, ∀ B : Bases M, eps Q Q' B = e) ∧
        ∀ z ∈ R, z.sum (fun B c => (c : ℝ) * eta Q Q' B) = 0 :=
  thm74b_of_span hS (fun z hz => (hRsq z hz).mem_ker) hR

/-- A square basis spans `ker_ℝ A_M`. -/
theorem span_of_basis {R : Set (Bases M →₀ ℤ)}
    (hR : Submodule.span ℤ R = LinearMap.ker (incidence M)) :
    ∀ u ∈ LinearMap.ker (incidence M), ∃ m : ℤ, m ≠ 0 ∧ m • u ∈ Submodule.span ℤ R :=
  fun u hu => ⟨1, one_ne_zero, by rw [one_smul, hR]; exact hu⟩

/-! ### The case `k = 0` -/

/-- If `∅` is a basis, there are no squares. -/
theorem not_isSquare_of_isBase_empty (h0 : M.IsBase ∅) {z : Bases M →₀ ℤ} :
    ¬ IsSquare M z := by
  rintro ⟨i, j, B, B', h₁, -, -, -, -⟩
  have h := h₁.ncard_eq_ncard_of_isBase h0
  rw [ncard_empty, Set.ncard_eq_zero (toFinite _)] at h
  exact (insert_nonempty i B).ne_empty h

/-- If `∅` is a basis, no set of squares spans `ker_ℝ A_M`, since `e_∅ ∈ ker_ℤ A_M`. -/
theorem not_span_of_isBase_empty (h0 : M.IsBase ∅) {R : Set (Bases M →₀ ℤ)}
    (hRsq : ∀ z ∈ R, IsSquare M z)
    (hR : ∀ u ∈ LinearMap.ker (incidence M), ∃ m : ℤ, m ≠ 0 ∧ m • u ∈ Submodule.span ℤ R) :
    False := by
  classical
  have hRe : R = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    exact fun z hz => not_isSquare_of_isBase_empty h0 (hRsq z hz)
  have hker : Finsupp.single (⟨∅, h0⟩ : Bases M) (1 : ℤ) ∈ LinearMap.ker (incidence M) := by
    rw [LinearMap.mem_ker]
    simp [incidence, Finsupp.linearCombination_single]
    rfl
  obtain ⟨m, hm, hmem⟩ := hR _ hker
  rw [hRe, Submodule.span_empty, Submodule.mem_bot, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at hmem
  exact hm hmem

/-- If `∅` is a basis (`k = 0`), then `ε_∅ = 1`, since `p_∅ = 1`. -/
theorem eps_of_isBase_empty (hS : Setup Q Q' M) (h0 : M.IsBase ∅) (B : Bases M) :
    eps Q Q' B = 1 := by
  classical
  have hB : B.1 = ∅ := by
    have h := B.2.ncard_eq_ncard_of_isBase h0
    rw [ncard_empty, Set.ncard_eq_zero (toFinite _)] at h
    exact h
  have hb : bset B = ∅ := by
    apply Finset.coe_injective
    rw [coe_bset, hB, Finset.coe_empty]
  have hk : k = 0 := by
    have := (hS.base_facts B).1
    rw [hb, Finset.card_empty] at this
    exact this.symm
  subst hk
  have hp : ∀ R : Matrix (Fin 0) (Fin n) ℝ, pl R ∅ = 1 := by
    intro R
    simp [pl, minorF, Matrix.det_isEmpty]
  simp only [eps, ratio, hb, hp, div_one]
  exact sgn_pos one_pos

/-- **Lemma 8.4.** If `𝓑(Q) = 𝓑(Q') = 𝓑` and `|p_I(Q')| = |p_I(Q)|` for all `I ∈ 𝓑`, then
`∏_{I ∈ 𝓑} ε_I^{u_I} = 1` for every `u ∈ ker_ℤ A_M`. (If `k = 0`, the only basis is `∅` and
`ε_∅ = 1`.) -/
theorem lemma84 (hS : Setup Q Q' M)
    (habs : ∀ B : Bases M, |pl Q' (bset B)| = |pl Q (bset B)|) :
    ∀ u ∈ LinearMap.ker (incidence M), u.prod (fun B c => eps Q Q' B ^ c) = 1 := by
  by_cases h0 : M.IsBase ∅
  · intro u _
    simp only [eps_of_isBase_empty hS h0, one_zpow]
    exact Finset.prod_const_one
  · have : M.RankPos := ⟨h0⟩
    exact lemma84_pos hS habs

/-- **Theorem 8.5(a).** Let `R` be a set of squares that spans `ker_ℝ A_M` (some nonzero multiple
of every `u ∈ ker_ℤ A_M` lies in the `ℤ`-span of `R`). Then `Q' = GQD` with `G ∈ GL(k, ℝ)` and
`D` invertible diagonal if and only if `zᵀη = 0` for every `z ∈ R`. (If `k = 0`, no such `R`
exists.) -/
theorem thm85a (hS : Setup Q Q' M) {R : Set (Bases M →₀ ℤ)}
    (hRsq : ∀ z ∈ R, IsSquare M z)
    (hR : ∀ u ∈ LinearMap.ker (incidence M), ∃ m : ℤ, m ≠ 0 ∧ m • u ∈ Submodule.span ℤ R) :
    (∃ (G : Matrix (Fin k) (Fin k) ℝ) (μ : Fin n → ℝ), G.det ≠ 0 ∧ (∀ i, μ i ≠ 0) ∧
        Q' = G * Q * diagonal μ) ↔
      ∀ z ∈ R, z.sum (fun B c => (c : ℝ) * eta Q Q' B) = 0 := by
  by_cases h0 : M.IsBase ∅
  · exact (not_span_of_isBase_empty h0 hRsq hR).elim
  · have : M.RankPos := ⟨h0⟩
    exact thm85a_pos hS hRsq hR

/-- **Theorem 8.5(b).** With `R` as in (a), `Q' = GQD` with `G ∈ GL(k, ℝ)` and `D` positive
diagonal if and only if `ε_I` is constant on `𝓑` and `zᵀη = 0` for every `z ∈ R`. -/
theorem thm85b (hS : Setup Q Q' M) {R : Set (Bases M →₀ ℤ)}
    (hRsq : ∀ z ∈ R, IsSquare M z)
    (hR : ∀ u ∈ LinearMap.ker (incidence M), ∃ m : ℤ, m ≠ 0 ∧ m • u ∈ Submodule.span ℤ R) :
    (∃ (G : Matrix (Fin k) (Fin k) ℝ) (μ : Fin n → ℝ), G.det ≠ 0 ∧ (∀ i, 0 < μ i) ∧
        Q' = G * Q * diagonal μ) ↔
      (∃ e : ℝ, ∀ B : Bases M, eps Q Q' B = e) ∧
        ∀ z ∈ R, z.sum (fun B c => (c : ℝ) * eta Q Q' B) = 0 := by
  by_cases h0 : M.IsBase ∅
  · exact (not_span_of_isBase_empty h0 hRsq hR).elim
  · have : M.RankPos := ⟨h0⟩
    exact thm85b_pos hS hRsq hR

/-! ### Corollary 8.6: cross ratios -/

/-- `|p_I(Q)|` as a unit, for `I ∈ 𝓑`. -/
noncomputable def absU (hS : Setup Q Q' M) (B : Bases M) : ℝˣ :=
  Units.mk0 |pl Q (bset B)| (abs_ne_zero.2 (hS.base_facts B).2.1)

/-- `∏_I |p_I(Q)|^{z_I}`; for an adjacent square `z = z_{i,j;S+a,S+b}` this is
`|cr_z(Q)| = |p_{S+a+i} p_{S+b+j} / (p_{S+a+j} p_{S+b+i})|` (`absCr_square`). -/
noncomputable def absCr (Q : Matrix (Fin k) (Fin n) ℝ) (z : Bases M →₀ ℤ) : ℝ :=
  z.prod (fun B c => |pl Q (bset B)| ^ c)

theorem absCr_eq_units (hS : Setup Q Q' M) (z : Bases M →₀ ℤ) :
    absCr Q z = ((Additive.toMul (Finsupp.linearCombination ℤ
      (fun B => Additive.ofMul (absU hS B)) z) : ℝˣ) : ℝ) := by
  rw [lc_units]
  rfl

theorem absCr_pos (hS : Setup Q Q' M) (z : Bases M →₀ ℤ) : 0 < absCr Q z := by
  unfold absCr Finsupp.prod
  exact Finset.prod_pos (fun B _ => zpow_pos (abs_pos.2 (hS.base_facts B).2.1) _)

/-- For a square `z = e_{B+i} - e_{B+j} - e_{B'+i} + e_{B'+j}`,
`absCr Q z = |p_{B+i} p_{B'+j} / (p_{B+j} p_{B'+i})|`, which is `|cr_z(Q)|` for
`B = S + a`, `B' = S + b`. -/
theorem absCr_square (hS : Setup Q Q' M) {i j : Fin n} {B B' : Set (Fin n)}
    (h₁ : M.IsBase (insert i B)) (h₂ : M.IsBase (insert j B))
    (h₃ : M.IsBase (insert i B')) (h₄ : M.IsBase (insert j B')) :
    absCr Q (Finsupp.single (⟨_, h₁⟩ : Bases M) 1 - Finsupp.single ⟨_, h₂⟩ 1
        - Finsupp.single ⟨_, h₃⟩ 1 + Finsupp.single ⟨_, h₄⟩ 1) =
      |pl Q (bset (⟨_, h₁⟩ : Bases M)) * pl Q (bset (⟨_, h₄⟩ : Bases M)) /
        (pl Q (bset (⟨_, h₂⟩ : Bases M)) * pl Q (bset (⟨_, h₃⟩ : Bases M)))| := by
  rw [absCr_eq_units hS]
  simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, toMul_add,
    toMul_sub, toMul_ofMul, Units.val_mul, Units.val_div_eq_div_val, absU, Units.val_mk0]
  rw [abs_div, abs_mul, abs_mul]
  have := (hS.base_facts (⟨_, h₂⟩ : Bases M)).2.1
  have := (hS.base_facts (⟨_, h₃⟩ : Bases M)).2.1
  field_simp

/-- `|cr_z(Q')| / |cr_z(Q)| = e^{zᵀη}`. -/
theorem absCr_ratio (hS : Setup Q Q' M) (z : Bases M →₀ ℤ) :
    absCr Q' z = Real.exp (z.sum (fun B c => (c : ℝ) * eta Q Q' B)) * absCr Q z := by
  classical
  have hS' : Setup Q' Q M := ⟨fun I => by rw [hS.bases I, hS.same I], fun I => (hS.same I).symm⟩
  unfold absCr
  rw [Finsupp.sum, Real.exp_sum, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun B _ => ?_)
  have hr := (hS.base_facts B).2.2.2
  have hp := (hS.base_facts B).2.1
  have e1 : |pl Q' (bset B)| = |ratio Q Q' B| * |pl Q (bset B)| := by
    rw [← abs_mul]; simp only [ratio]; field_simp
  rw [e1, mul_zpow, eta, ← Real.log_zpow, Real.exp_log (zpow_pos (abs_pos.2 hr) _)]

theorem absCr_eq_iff (hS : Setup Q Q' M) (z : Bases M →₀ ℤ) :
    absCr Q' z = absCr Q z ↔ z.sum (fun B c => (c : ℝ) * eta Q Q' B) = 0 := by
  rw [absCr_ratio hS]
  have := (absCr_pos hS z).ne'
  constructor
  · intro h
    have : Real.exp (z.sum (fun B c => (c : ℝ) * eta Q Q' B)) = 1 := by
      field_simp at h
      nlinarith [h, absCr_pos hS z]
    exact Real.exp_eq_one_iff _ |>.1 this
  · intro h
    rw [h, Real.exp_zero, one_mul]

/-- **Corollary 8.6(a).** Let `R` be a set of adjacent squares that spans `ker_ℝ A_M`, for
instance an adjacent square basis. Then `Q' = GQD` with `G ∈ GL(k, ℝ)` and `D` invertible
diagonal if and only if `|cr_z(Q')| = |cr_z(Q)|` for every `z ∈ R`. -/
theorem cor86a (hS : Setup Q Q' M) {R : Set (Bases M →₀ ℤ)}
    (hRsq : ∀ z ∈ R, IsAdjSquare M z)
    (hR : ∀ u ∈ LinearMap.ker (incidence M), ∃ m : ℤ, m ≠ 0 ∧ m • u ∈ Submodule.span ℤ R) :
    (∃ (G : Matrix (Fin k) (Fin k) ℝ) (μ : Fin n → ℝ), G.det ≠ 0 ∧ (∀ i, μ i ≠ 0) ∧
        Q' = G * Q * diagonal μ) ↔ ∀ z ∈ R, absCr Q' z = absCr Q z := by
  rw [thm85a hS (fun z hz => (hRsq z hz).isSquare) hR]
  exact forall₂_congr fun z _ => (absCr_eq_iff hS z).symm

/-- **Corollary 8.6(b).** With `R` as in (a), `Q' = GQD` with `G ∈ GL(k, ℝ)` and `D` positive
diagonal if and only if `ε_I` is constant on `𝓑` and `|cr_z(Q')| = |cr_z(Q)|` for every
`z ∈ R`. -/
theorem cor86b (hS : Setup Q Q' M) {R : Set (Bases M →₀ ℤ)}
    (hRsq : ∀ z ∈ R, IsAdjSquare M z)
    (hR : ∀ u ∈ LinearMap.ker (incidence M), ∃ m : ℤ, m ≠ 0 ∧ m • u ∈ Submodule.span ℤ R) :
    (∃ (G : Matrix (Fin k) (Fin k) ℝ) (μ : Fin n → ℝ), G.det ≠ 0 ∧ (∀ i, 0 < μ i) ∧
        Q' = G * Q * diagonal μ) ↔
      (∃ e : ℝ, ∀ B : Bases M, eps Q Q' B = e) ∧ ∀ z ∈ R, absCr Q' z = absCr Q z := by
  rw [thm85b hS (fun z hz => (hRsq z hz).isSquare) hR]
  exact and_congr_right fun _ => forall₂_congr fun z _ => (absCr_eq_iff hS z).symm

/-- **Degenerate adjacent squares.** If `z = z_{i,j;S+a,S+b}` and `S+a+b = B ∪ B'` or
`S+i+j` is not a basis, then `|cr_z(Q)| = 1` for every `Q` with `𝓑(Q) = 𝓑`: the condition of
Corollary 8.6 holds automatically for such `z`. -/
theorem absCr_degenerate (hS : Setup Q Q' M) {i j : Fin n} {B B' : Set (Fin n)}
    (h₁ : M.IsBase (insert i B)) (h₂ : M.IsBase (insert j B))
    (h₃ : M.IsBase (insert i B')) (h₄ : M.IsBase (insert j B')) (hij : i ≠ j) (hiB : i ∉ B)
    (hjB : j ∉ B) (hiB' : i ∉ B') (hjB' : j ∉ B') (hc : (B \ B').encard = 1)
    (hdeg : ¬ M.IsBase (B ∪ B') ∨ ¬ M.IsBase (insert i (insert j (B ∩ B')))) :
    absCr Q (Finsupp.single (⟨_, h₁⟩ : Bases M) 1 - Finsupp.single ⟨_, h₂⟩ 1
        - Finsupp.single ⟨_, h₃⟩ 1 + Finsupp.single ⟨_, h₄⟩ 1) = 1 := by
  classical
  rw [absCr_square hS]
  obtain ⟨a, b, hab, haS, hbS, hB, hB'⟩ := adjSquare_data h₁ h₃ hiB hiB' hc
  set S := B ∩ B' with hSdef
  have hai : a ≠ i := fun h => hiB (h ▸ (hB ▸ mem_insert a S))
  have haj : a ≠ j := fun h => hjB (h ▸ (hB ▸ mem_insert a S))
  have hbi : b ≠ i := fun h => hiB' (h ▸ (hB' ▸ mem_insert b S))
  have hbj : b ≠ j := fun h => hjB' (h ▸ (hB' ▸ mem_insert b S))
  have hiS : i ∉ S.toFinset := fun h => hiB (Set.mem_toFinset.1 h).1
  have hjS : j ∉ S.toFinset := fun h => hjB (Set.mem_toFinset.1 h).1
  have haS' : a ∉ S.toFinset := by simpa using haS
  have hbS' : b ∉ S.toFinset := by simpa using hbS
  have hins : ∀ {x y : Fin n} {C : Set (Fin n)}, C = insert x S →
      insert y C = insert x (insert y S) := by
    intro x y C hC
    ext t
    have := Set.ext_iff.1 hC t
    simp only [mem_insert_iff] at this ⊢
    tauto
  have e₁ : bset (⟨_, h₁⟩ : Bases M) = insert a (insert i S.toFinset) := bset_eq_insert (hins hB)
  have e₂ : bset (⟨_, h₂⟩ : Bases M) = insert a (insert j S.toFinset) := bset_eq_insert (hins hB)
  have e₃ : bset (⟨_, h₃⟩ : Bases M) = insert b (insert i S.toFinset) := bset_eq_insert (hins hB')
  have e₄ : bset (⟨_, h₄⟩ : Bases M) = insert b (insert j S.toFinset) := bset_eq_insert (hins hB')
  have hk : S.toFinset.card + 2 = k := by
    have := (hS.base_facts (⟨_, h₁⟩ : Bases M)).1
    rw [e₁, Finset.card_insert_of_notMem (by simp [hai, haS']),
      Finset.card_insert_of_notMem hiS] at this
    omega
  obtain ⟨σ₁, σ₂, σ₃, -, hσ₂, hσ₃, hgp⟩ := gp3 S.toFinset hk hab hai haj hbi hbj hij haS' hbS'
    hiS hjS
  -- the first term vanishes
  have hx0 : pl Q (insert a (insert b S.toFinset)) * pl Q (insert i (insert j S.toFinset)) = 0 := by
    have hzero : ∀ I : Finset (Fin n), I.card = k → ¬ M.IsBase (I : Set (Fin n)) → pl Q I = 0 := by
      intro I hI hIb
      by_contra h
      exact hIb ((hS.bases I).2 ⟨hI, h⟩)
    rcases hdeg with h | h
    · apply mul_eq_zero_of_left
      apply hzero
      · rw [Finset.card_insert_of_notMem (by simp [hab, haS']), Finset.card_insert_of_notMem hbS']
        omega
      · have e : ((insert a (insert b S.toFinset) : Finset (Fin n)) : Set (Fin n)) = B ∪ B' := by
          rw [Finset.coe_insert, Finset.coe_insert, Set.coe_toFinset, hB, hB']
          ext x
          simp only [mem_insert_iff, mem_union]
          constructor
          · rintro (h | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inr h)
          · rintro ((h | h) | (h | h))
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
        rwa [e]
    · apply mul_eq_zero_of_right
      apply hzero
      · rw [Finset.card_insert_of_notMem (by simp [hij, hiS]), Finset.card_insert_of_notMem hjS]
        omega
      · rw [Finset.coe_insert, Finset.coe_insert, Set.coe_toFinset]
        exact h
  have h0 := hgp Q
  rw [hx0, mul_zero, zero_add] at h0
  have habs : |pl Q (insert a (insert i S.toFinset)) * pl Q (insert b (insert j S.toFinset))| =
      |pl Q (insert a (insert j S.toFinset)) * pl Q (insert b (insert i S.toFinset))| := by
    have h1 : σ₂ * (pl Q (insert a (insert i S.toFinset)) * pl Q (insert b (insert j S.toFinset))) =
        -(σ₃ * (pl Q (insert a (insert j S.toFinset)) * pl Q (insert b (insert i S.toFinset)))) := by
      linarith
    have h2 := congrArg abs h1
    simp only [abs_neg, abs_mul, hσ₂, hσ₃, one_mul] at h2
    rw [abs_mul, abs_mul]
    exact h2
  rw [e₁, e₂, e₃, e₄, abs_div, habs]
  have h2 := (hS.base_facts (⟨_, h₂⟩ : Bases M)).2.1
  have h3 := (hS.base_facts (⟨_, h₃⟩ : Bases M)).2.1
  rw [e₂] at h2
  rw [e₃] at h3
  exact div_self (abs_ne_zero.2 (mul_ne_zero h2 h3))

end SquareBasis
