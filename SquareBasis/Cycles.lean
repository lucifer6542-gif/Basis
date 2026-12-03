module

public import SquareBasis.AdjDirectSum

/-!
# Adjacent squares and induced `4`-cycles of the basis graph (Section 1 of the revised paper)

In the basis graph of `M` two bases are joined when they differ in exactly one element
(`|X \ Y| = 1`).

* `adjSquare_cycle` — the four bases `D+a+i, D+a+j, D+b+j, D+b+i` of an adjacent square form,
  in this cyclic order, an induced `4`-cycle: consecutive bases differ in one element, opposite
  ones in two.
* `isAdjSquare_of_cycle` — conversely, if bases `A, C, A', C'` form an induced `4`-cycle, then
  `e_A - e_C - e_{C'} + e_{A'}` is an adjacent square.
-/

@[expose] public section

namespace SquareBasis

open Matroid Set

universe u

variable {α : Type u}

/-- The four bases of an adjacent square `z_{i,j;B,B'}` form, in the cyclic order
`B+i, B+j, B'+j, B'+i`, an induced `4`-cycle of the basis graph. -/
theorem adjSquare_cycle {M : Matroid α} [M.Finite] {i j : α} {B B' : Set α}
    (h₁ : M.IsBase (insert i B)) (h₃ : M.IsBase (insert i B')) (hij : i ≠ j) (hiB : i ∉ B)
    (hjB : j ∉ B) (hiB' : i ∉ B') (hjB' : j ∉ B') (hc : (B \ B').encard = 1) :
    (insert i B \ insert j B).encard = 1 ∧ (insert j B \ insert j B').encard = 1 ∧
      (insert j B' \ insert i B').encard = 1 ∧ (insert i B' \ insert i B).encard = 1 ∧
      (insert i B \ insert j B').encard = 2 ∧ (insert j B \ insert i B').encard = 2 := by
  have hfB : B.Finite := M.ground_finite.subset ((subset_insert _ _).trans h₁.subset_ground)
  have hfB' : B'.Finite := M.ground_finite.subset ((subset_insert _ _).trans h₃.subset_ground)
  have hc' : (B' \ B).encard = 1 := by
    rw [← encard_sdiff_comm hfB hfB' (ncard_eq_of_isBase_insert h₁ h₃ hiB hiB'
      (M.ground_finite.subset h₁.subset_ground) (M.ground_finite.subset h₃.subset_ground))]
    exact hc
  have e1 : ∀ {y y' : α} {C : Set α}, y ≠ y' → y ∉ C → insert y C \ insert y' C = {y} := by
    intro y y' C hyy' hy
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro ⟨h | h, -, hx⟩
      · exact h
      · exact absurd h hx
    · rintro rfl
      exact ⟨Or.inl rfl, hyy', hy⟩
  have e2 : ∀ {y : α} {C C' : Set α}, y ∉ C → insert y C \ insert y C' = C \ C' := by
    intro y C C' hy
    ext x
    simp only [mem_sdiff, mem_insert_iff, not_or]
    constructor
    · rintro ⟨h | h, hxy, hx⟩
      · exact absurd h hxy
      · exact ⟨h, hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨Or.inr h, fun e => hy (e ▸ h), hx⟩
  have e5 : ∀ {y y' : α}, y ≠ y' → y ∉ B → y' ∉ B → y ∉ B' →
      insert y B \ insert y' B' = insert y (B \ B') := by
    intro y y' hyy' hy hy'B hy'
    ext x
    simp only [mem_sdiff, mem_insert_iff, not_or]
    constructor
    · rintro ⟨h | h, -, hx⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
    · rintro (rfl | ⟨h, hx⟩)
      · exact ⟨Or.inl rfl, hyy', hy'⟩
      · exact ⟨Or.inr h, fun e => hy'B (e ▸ h), hx⟩
  have h2 : ∀ {y : α}, y ∉ B → (insert y (B \ B')).encard = 2 := by
    intro y hy
    rw [Set.encard_insert_of_notMem (fun h : y ∈ B \ B' => hy h.1), hc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1 hij hiB, encard_singleton]
  · rw [e2 hjB, hc]
  · rw [e1 hij.symm hjB', encard_singleton]
  · rw [e2 hiB', hc']
  · rw [e5 hij hiB hjB hiB', h2 hiB]
  · rw [e5 hij.symm hjB hiB hjB', h2 hjB]

/-- Two bases at distance one: `Y = X - d + c`. -/
theorem exists_exchange_of_encard {M : Matroid α} [M.Finite] {X Y : Set α} (hX : M.IsBase X)
    (hY : M.IsBase Y) (h : (X \ Y).encard = 1) :
    ∃ d c, d ∈ X ∧ d ∉ Y ∧ c ∈ Y ∧ c ∉ X ∧ Y = insert c (X \ {d}) := by
  have hfX : X.Finite := M.ground_finite.subset hX.subset_ground
  have hfY : Y.Finite := M.ground_finite.subset hY.subset_ground
  have h' : (Y \ X).encard = 1 := by
    rw [← encard_sdiff_comm hfX hfY (hX.ncard_eq_ncard_of_isBase hY)]
    exact h
  obtain ⟨d, hd⟩ := Set.encard_eq_one.1 h
  obtain ⟨c, hc⟩ := Set.encard_eq_one.1 h'
  have hdX : d ∈ X \ Y := hd ▸ mem_singleton d
  have hcY : c ∈ Y \ X := hc ▸ mem_singleton c
  refine ⟨d, c, hdX.1, hdX.2, hcY.1, hcY.2, ?_⟩
  ext t
  simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  constructor
  · intro ht
    by_cases htX : t ∈ X
    · right
      refine ⟨htX, fun e => ?_⟩
      exact hdX.2 (e ▸ ht)
    · left
      have : t ∈ Y \ X := ⟨ht, htX⟩
      rw [hc] at this
      exact this
  · rintro (rfl | ⟨htX, htd⟩)
    · exact hcY.1
    · by_contra htY
      have : t ∈ X \ Y := ⟨htX, htY⟩
      rw [hd] at this
      exact htd this

/-- Conversely, bases `A, C, A', C'` forming an induced `4`-cycle of the basis graph give the
adjacent square `e_A - e_C - e_{C'} + e_{A'}`. -/
theorem isAdjSquare_of_cycle {M : Matroid α} [M.Finite] {A C A' C' : Set α}
    (hA : M.IsBase A) (hC : M.IsBase C) (hA' : M.IsBase A') (hC' : M.IsBase C')
    (h1 : (A \ C).encard = 1) (h2 : (C \ A').encard = 1) (h3 : (A' \ C').encard = 1)
    (h4 : (C' \ A).encard = 1) (hAA' : A ≠ A') (hCC' : C ≠ C')
    (hAA'1 : (A \ A').encard ≠ 1) (hCC'1 : (C \ C').encard ≠ 1) :
    IsAdjSquare M (Finsupp.single (⟨A, hA⟩ : Bases M) 1 - Finsupp.single ⟨C, hC⟩ 1
      - Finsupp.single ⟨C', hC'⟩ 1 + Finsupp.single ⟨A', hA'⟩ 1) := by
  classical
  have hfA : A.Finite := M.ground_finite.subset hA.subset_ground
  -- `C = A - x + u`
  obtain ⟨x, u, hxA, hxC, huC, huA, hCeq⟩ := exists_exchange_of_encard hA hC h1
  -- `A' = C - y + w`
  obtain ⟨y, w, hyC, hyA', hwA', hwC, hA'eq⟩ := exists_exchange_of_encard hC hA' h2
  have hmemC : ∀ t, t ∈ C ↔ t = u ∨ (t ∈ A ∧ t ≠ x) := by
    intro t; rw [hCeq]; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  have hmemA' : ∀ t, t ∈ A' ↔ t = w ∨ (t ∈ C ∧ t ≠ y) := by
    intro t; rw [hA'eq]; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  -- `y ≠ u`: otherwise `A' = A - x + w` is equal or adjacent to `A`
  have hyu : y ≠ u := by
    rintro rfl
    have hmem : ∀ t, t ∈ A' ↔ t = w ∨ (t ∈ A ∧ t ≠ x) := by
      intro t
      rw [hmemA', hmemC]
      constructor
      · rintro (h | ⟨h | h, h'⟩)
        · exact Or.inl h
        · exact absurd h h'
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, fun e => huA (e ▸ h.1)⟩
    by_cases hwx : w = x
    · apply hAA'
      ext t
      rw [hmem]
      constructor
      · intro ht
        by_cases htx : t = x
        · exact Or.inl (htx.trans hwx.symm)
        · exact Or.inr ⟨ht, htx⟩
      · rintro (h | h)
        · exact h ▸ hwx ▸ hxA
        · exact h.1
    · apply hAA'1
      have : A \ A' = {x} := by
        ext t
        simp only [mem_sdiff, mem_singleton_iff, hmem, not_or, not_and, not_not]
        constructor
        · rintro ⟨htA, -, h⟩
          exact h htA
        · rintro rfl
          exact ⟨hxA, Ne.symm hwx, fun _ => rfl⟩
      rw [this, encard_singleton]
  have hyA : y ∈ A := ((hmemC y).1 hyC).resolve_left hyu |>.1
  have hyx : y ≠ x := ((hmemC y).1 hyC).resolve_left hyu |>.2
  have hwu : w ≠ u := fun h => hwC (h ▸ huC)
  -- `w ∉ A` and `w ≠ x`: otherwise `A'` is adjacent to `A`
  have hwx : w ≠ x := by
    rintro rfl
    apply hAA'1
    have : A \ A' = {y} := by
      ext t
      simp only [mem_sdiff, mem_singleton_iff, hmemA', hmemC, not_or, not_and, not_not]
      constructor
      · rintro ⟨htA, htx, h⟩
        exact h (Or.inr ⟨htA, htx⟩)
      · rintro rfl
        exact ⟨hyA, hyx, fun _ => rfl⟩
    rw [this, encard_singleton]
  have hwA : w ∉ A := fun h => hwC ((hmemC w).2 (Or.inr ⟨h, hwx⟩))
  -- the common part `S = A - x - y`
  set S := A \ {x, y} with hS
  have hxS : x ∉ S := fun h => h.2 (Or.inl rfl)
  have hyS : y ∉ S := fun h => h.2 (Or.inr rfl)
  have huS : u ∉ S := fun h => huA h.1
  have hwS : w ∉ S := fun h => hwA h.1
  have hmemS : ∀ t, t ∈ S ↔ t ∈ A ∧ t ≠ x ∧ t ≠ y := by
    intro t; simp only [hS, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  have hAS : A = insert x (insert y S) := by
    ext t
    simp only [mem_insert_iff, hmemS]
    constructor
    · intro ht
      by_cases htx : t = x
      · exact Or.inl htx
      · by_cases hty : t = y
        · exact Or.inr (Or.inl hty)
        · exact Or.inr (Or.inr ⟨ht, htx, hty⟩)
    · rintro (rfl | rfl | ⟨ht, -⟩)
      · exact hxA
      · exact hyA
      · exact ht
  have hCS : ∀ t, t ∈ C ↔ t = u ∨ t = y ∨ t ∈ S := by
    intro t
    rw [hmemC, hmemS]
    constructor
    · rintro (h | ⟨ht, htx⟩)
      · exact Or.inl h
      · by_cases hty : t = y
        · exact Or.inr (Or.inl hty)
        · exact Or.inr (Or.inr ⟨ht, htx, hty⟩)
    · rintro (h | rfl | ⟨ht, htx, -⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hyA, hyx⟩
      · exact Or.inr ⟨ht, htx⟩
  have hA'S : ∀ t, t ∈ A' ↔ t = w ∨ t = u ∨ t ∈ S := by
    intro t
    rw [hmemA', hCS]
    constructor
    · rintro (h | ⟨h | h | h, hty⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h hty
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl h, fun e => hyu (e.symm.trans h)⟩
      · exact Or.inr ⟨Or.inr (Or.inr h), fun e => hyS (e ▸ h)⟩
  -- `C' = A - h + g` with `g ∈ {u, w}` and `h ∈ {x, y}`
  have h4' : (A \ C').encard = 1 := by
    rw [encard_sdiff_comm hfA (M.ground_finite.subset hC'.subset_ground)
      (hA.ncard_eq_ncard_of_isBase hC')]
    exact h4
  obtain ⟨h, g, hhA, hhC', hgC', hgA, hC'eq⟩ := exists_exchange_of_encard hA hC' h4'
  have hmemC' : ∀ t, t ∈ C' ↔ t = g ∨ (t ∈ A ∧ t ≠ h) := by
    intro t; rw [hC'eq]; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
  obtain ⟨e, he⟩ := Set.encard_eq_one.1 h3
  have hA'C' : ∀ t, t ∈ A' → t ∉ C' → t = e := by
    intro t ht ht'
    have : t ∈ A' \ C' := ⟨ht, ht'⟩
    rw [he] at this
    exact this
  have huC'iff : u ∈ C' ↔ u = g := by
    rw [hmemC']
    exact ⟨fun h' => h'.resolve_right (fun h'' => huA h''.1), Or.inl⟩
  have hwC'iff : w ∈ C' ↔ w = g := by
    rw [hmemC']
    exact ⟨fun h' => h'.resolve_right (fun h'' => hwA h''.1), Or.inl⟩
  have hg : g = u ∨ g = w := by
    by_contra hg
    push Not at hg
    have h1' := hA'C' u ((hA'S u).2 (Or.inr (Or.inl rfl))) (fun h' => hg.1 ((huC'iff.1 h').symm))
    have h2' := hA'C' w ((hA'S w).2 (Or.inl rfl)) (fun h' => hg.2 ((hwC'iff.1 h').symm))
    exact hwu (h2'.trans h1'.symm)
  have hh : h = x ∨ h = y := by
    by_contra hh
    push Not at hh
    have hhS : h ∈ S := (hmemS h).2 ⟨hhA, hh.1, hh.2⟩
    have e1 := hA'C' h ((hA'S h).2 (Or.inr (Or.inr hhS))) hhC'
    -- the element of `{u, w}` different from `g` is in `A' \ C'` too
    rcases hg with rfl | rfl
    · have e2 := hA'C' w ((hA'S w).2 (Or.inl rfl)) (fun h' => hwu (hwC'iff.1 h'))
      exact hwS (e2.trans e1.symm ▸ hhS)
    · have e2 := hA'C' u ((hA'S u).2 (Or.inr (Or.inl rfl)))
        (fun h' => hwu (huC'iff.1 h').symm)
      exact huS (e2.trans e1.symm ▸ hhS)
  -- the four cases; three contradict `C ≠ C'` or `C ≁ C'`
  have hC'S : C' = insert w (insert x S) := by
    have hmem2 : ∀ t, t ∈ C' ↔ t = g ∨ (t ∈ A ∧ t ≠ h) := hmemC'
    rcases hh with hhx | hhy <;> rcases hg with hgu | hgw
    · -- `C' = A - x + u = C`
      simp only [hhx, hgu] at hmem2
      exfalso
      apply hCC'
      ext t
      rw [hCS, hmem2, hmemS]
      constructor
      · rintro (h' | h' | ⟨h', h'', -⟩)
        · exact Or.inl h'
        · exact Or.inr ⟨h' ▸ hyA, h' ▸ hyx⟩
        · exact Or.inr ⟨h', h''⟩
      · rintro (h' | ⟨h', h''⟩)
        · exact Or.inl h'
        · by_cases hty : t = y
          · exact Or.inr (Or.inl hty)
          · exact Or.inr (Or.inr ⟨h', h'', hty⟩)
    · -- `C' = A - x + w`, so `C \ C' = {u}`
      simp only [hhx, hgw] at hmem2
      exfalso
      apply hCC'1
      have : C \ C' = {u} := by
        ext t
        simp only [mem_sdiff, mem_singleton_iff, hCS, hmem2, hmemS, not_or, not_and, not_not]
        constructor
        · rintro ⟨h' | h' | ⟨h', h'', h'''⟩, h₁, h₂⟩
          · exact h'
          · exact absurd (h₂ (h' ▸ hyA)) (h' ▸ hyx)
          · exact absurd (h₂ h') h''
        · rintro rfl
          exact ⟨Or.inl rfl, hwu.symm, fun h' => absurd h' huA⟩
      rw [this, encard_singleton]
    · -- `C' = A - y + u`, so `C \ C' = {y}`
      simp only [hhy, hgu] at hmem2
      exfalso
      apply hCC'1
      have : C \ C' = {y} := by
        ext t
        simp only [mem_sdiff, mem_singleton_iff, hCS, hmem2, hmemS, not_or, not_and, not_not]
        constructor
        · rintro ⟨h' | h' | ⟨h', h'', h'''⟩, h₁, h₂⟩
          · exact absurd h' h₁
          · exact h'
          · exact absurd (h₂ h') h'''
        · rintro rfl
          exact ⟨Or.inr (Or.inl rfl), hyu, fun _ => rfl⟩
      rw [this, encard_singleton]
    · -- `C' = A - y + w`
      simp only [hhy, hgw] at hmem2
      ext t
      rw [hmem2]
      simp only [mem_insert_iff, hmemS]
      constructor
      · rintro (h' | ⟨h', h''⟩)
        · exact Or.inl h'
        · by_cases htx : t = x
          · exact Or.inr (Or.inl htx)
          · exact Or.inr (Or.inr ⟨h', htx, h''⟩)
      · rintro (h' | h' | ⟨h', -, h''⟩)
        · exact Or.inl h'
        · exact Or.inr ⟨h' ▸ hxA, h' ▸ hyx.symm⟩
        · exact Or.inr ⟨h', h''⟩
  -- the square `z_{x,u; S+y, S+w}`
  have hCS' : C = insert u (insert y S) := by
    ext t; simp only [mem_insert_iff]; exact hCS t
  have hA'S' : A' = insert u (insert w S) := by
    ext t
    simp only [mem_insert_iff]
    rw [hA'S]
    constructor
    · rintro (h' | h' | h')
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
    · rintro (h' | h' | h')
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
  have b₁ : M.IsBase (insert x (insert y S)) := hAS ▸ hA
  have b₂ : M.IsBase (insert u (insert y S)) := hCS' ▸ hC
  have b₃ : M.IsBase (insert x (insert w S)) := by
    rw [show insert x (insert w S) = insert w (insert x S) from insert_comm _ _ _, ← hC'S]
    exact hC'
  have b₄ : M.IsBase (insert u (insert w S)) := hA'S' ▸ hA'
  have hxu : x ≠ u := fun h' => huA (h' ▸ hxA)
  have hyw : y ≠ w := fun h' => hwA (h' ▸ hyA)
  refine ⟨x, u, insert y S, insert w S, b₁, b₂, b₃, b₄, hxu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h'
    have : y ∈ insert w S := h' ▸ mem_insert y S
    rcases this with h'' | h''
    · exact hyw h''
    · exact hyS h''
  · rintro (h' | h')
    · exact hyx h'.symm
    · exact hxS h'
  · rintro (h' | h')
    · exact hyu h'.symm
    · exact huS h'
  · rintro (h' | h')
    · exact hwx h'.symm
    · exact hxS h'
  · rintro (h' | h')
    · exact hwu h'.symm
    · exact huS h'
  · have : insert y S \ insert w S = {y} := by
      ext t
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
      constructor
      · rintro ⟨h' | h', -, h''⟩
        · exact h'
        · exact absurd h' h''
      · rintro rfl
        exact ⟨Or.inl rfl, hyw, hyS⟩
    rw [this, encard_singleton]
  · have c₁ : (⟨A, hA⟩ : Bases M) = ⟨_, b₁⟩ := Subtype.ext hAS
    have c₂ : (⟨C, hC⟩ : Bases M) = ⟨_, b₂⟩ := Subtype.ext hCS'
    have c₃ : (⟨C', hC'⟩ : Bases M) = ⟨_, b₃⟩ := Subtype.ext (hC'S.trans (insert_comm _ _ _))
    have c₄ : (⟨A', hA'⟩ : Bases M) = ⟨_, b₄⟩ := Subtype.ext hA'S'
    rw [c₁, c₂, c₃, c₄]

end SquareBasis
