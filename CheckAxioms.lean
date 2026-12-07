import SquareBasis

/-! Prints the main statements and the axioms their proofs depend on.
Expected for every line: `[propext, Classical.choice, Quot.sound]` (no `sorryAx`). -/

-- Theorem 1.1
#check @SquareBasis.square_basis_theorem_paper
#print axioms SquareBasis.square_basis_theorem_paper
#print axioms SquareBasis.thm11

-- Figure 1
#print axioms SquareBasis.figure1

-- Section 2
#print axioms SquareBasis.lemma22
#print axioms SquareBasis.prop23a
#print axioms SquareBasis.prop23b
#print axioms SquareBasis.prop23b_full
#print axioms SquareBasis.prop23c
#print axioms SquareBasis.hasSquareBasis_dual_iff

-- Section 3
#print axioms SquareBasis.prop31
#print axioms SquareBasis.mem_ker_iff_split
#print axioms SquareBasis.step3
#print axioms SquareBasis.tensor_basis
#print axioms SquareBasis.forest_basis
#print axioms SquareBasis.sq1
#print axioms SquareBasis.sq2
#print axioms SquareBasis.sq3

-- Section 4
#print axioms SquareBasis.lemma41
#print axioms SquareBasis.lemma41_full
#print axioms SquareBasis.thm42
#print axioms SquareBasis.thm43
#print axioms SquareBasis.prop44_iff
#print axioms SquareBasis.thm45
#print axioms SquareBasis.thm46

-- Section 5
#print axioms SquareBasis.lemma51
#print axioms SquareBasis.lemma52
#print axioms SquareBasis.prop53

-- Section 6
#print axioms SquareBasis.lemma61
#print axioms SquareBasis.prop62
#print axioms SquareBasis.example63
#print axioms SquareBasis.example63_z

-- Section 7
#print axioms SquareBasis.cor71
#print axioms SquareBasis.cor71_height
#print axioms SquareBasis.codim_eq
#print axioms SquareBasis.cor71_exists
#print axioms SquareBasis.cor71_minimal
#print axioms SquareBasis.binom_square
#print axioms SquareBasis.thm74a
#print axioms SquareBasis.thm74b
#print axioms SquareBasis.thm74b_of_span
#print axioms SquareBasis.thm74_unique
#print axioms SquareBasis.thm74b_unique
#print axioms SquareBasis.remark75

-- Section 8
#print axioms SquareBasis.prop82

-- Tutte's theorem
#print axioms SquareBasis.tutte_minor

-- Revised paper (v2): Theorem 1.2 and Section 6
#check @SquareBasis.adjacent_square_basis_theorem_paper
#print axioms SquareBasis.adjacent_square_basis_theorem_paper
#print axioms SquareBasis.thm12
#print axioms SquareBasis.span_adjSquares
#print axioms SquareBasis.lemma61a
#print axioms SquareBasis.hasAdjSquareBasis_dual_iff
#print axioms SquareBasis.adj_dsum
#print axioms SquareBasis.basisGraph_conn
#print axioms SquareBasis.lemma63
#print axioms SquareBasis.lemma64_edge
#print axioms SquareBasis.lemma64
#print axioms SquareBasis.lemma65
#print axioms SquareBasis.extCut_modularCut
#print axioms SquareBasis.vertex_iff
#print axioms SquareBasis.edge_of_tutteAdjacent
#print axioms TutteFormalization.path_theorem
#print axioms SquareBasis.prop67
#print axioms SquareBasis.thm12_conn
#print axioms SquareBasis.thm45_of_tutte

-- Revised paper (v2): Section 8
#print axioms SquareBasis.cor81_adj
#print axioms SquareBasis.three_term
#print axioms SquareBasis.gp3
#print axioms SquareBasis.lemma84
#print axioms SquareBasis.thm85a
#print axioms SquareBasis.thm85b
#print axioms SquareBasis.absCr_square
#print axioms SquareBasis.cor86a
#print axioms SquareBasis.cor86b
#print axioms SquareBasis.absCr_degenerate
#print axioms SquareBasis.remark87
#print axioms SquareBasis.adjSquare_cycle
#print axioms SquareBasis.isAdjSquare_of_cycle
#print axioms SquareBasis.tutteAdjacent_of_not_subset_union
#print axioms SquareBasis.edge_iff
#print axioms SquareBasis.eps_of_isBase_empty
#print axioms SquareBasis.not_span_of_isBase_empty

-- further results named in the README table
#print axioms SquareBasis.hasAdjSquareBasis_paper
#print axioms SquareBasis.IsAdjSquare.dualMap
#print axioms SquareBasis.tensor_family_li
#print axioms SquareBasis.sq1_adj
#print axioms SquareBasis.sq2_adj
#print axioms SquareBasis.sq3_adj
#print axioms SquareBasis.adjSqAdj_of_h1Adj
#print axioms SquareBasis.lift_of_adjSqAdj
#print axioms SquareBasis.sign_core
#print axioms SquareBasis.ratio_adj

-- rank A_M over ℚ (the rank used in the paper) and the counts N - rank A_M
#check @SquareBasis.finrank_range_incidence_eq_rankQ
#print axioms SquareBasis.finrank_int_span_eq_finrank_rat_span
#print axioms SquareBasis.finrank_range_incidence_eq_rankQ
#print axioms SquareBasis.codim_eq_Q
#print axioms SquareBasis.thm11_Q
#print axioms SquareBasis.thm12_Q
#print axioms SquareBasis.cor71_height_Q
#print axioms SquareBasis.lemma61_Q
#print axioms SquareBasis.rank_unif_Q
