import Laplacian

open scoped BigOperators

theorem nonnegative_matrix_compound (A : Matrix (Fin 6) (Fin 6) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) :
    ∀ i j, 0 ≤ bapatSunderFirstCompound A i j := by
  intro i j
  unfold bapatSunderFirstCompound Matrix.permanent
  apply mul_nonneg (hA i j)
  exact Finset.sum_nonneg fun p _ => Finset.prod_nonneg fun k _ => hA _ _

theorem witness_requires_negative_entry (A : Matrix (Fin 6) (Fin 6) ℝ)
    (hA : A.PosSemidef) (x : Fin 6 → ℝ)
    (hx : A.permanent * (∑ i, (x i)^2) <
      ∑ i, ∑ j, x i * bapatSunderFirstCompound A i j * x j) :
    ∃ i j, i ≠ j ∧ A i j < 0 := by
  by_contra! h
  have hn : ∀ i j, 0 ≤ A i j := by
    intro i j
    by_cases he : i = j
    · subst j
      exact hA.diag_nonneg
    · exact h i j he
  exact (not_lt_of_ge (first_compound_nonnegative_entries A
    (Matrix.isHermitian_iff_isSymm.mp hA.1) (nonnegative_matrix_compound A hn) x)) hx

#print axioms witness_requires_negative_entry
