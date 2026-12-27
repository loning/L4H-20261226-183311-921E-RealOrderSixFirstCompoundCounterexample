import RowSum

open scoped BigOperators

private theorem sum_swap_mul {n : Type*} [Fintype n]
    (c : Matrix n n ℝ) (hc : c.IsSymm) (x : n → ℝ) :
    (∑ i, ∑ j, c i j * (x j)^2) = ∑ i, ∑ j, c i j * (x i)^2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hc.apply i j]

theorem compound_laplacian (A : Matrix (Fin 6) (Fin 6) ℝ) (hA : A.IsSymm)
    (x : Fin 6 → ℝ) :
    (∑ i, ∑ j, bapatSunderFirstCompound A i j * (x i - x j)^2) =
      2 * (A.permanent * ∑ i, (x i)^2 -
        ∑ i, ∑ j, x i * bapatSunderFirstCompound A i j * x j) := by
  let c := bapatSunderFirstCompound A
  have hsum :
      (∑ i, ∑ j, c i j * (x i)^2) = A.permanent * ∑ i, (x i)^2 := by
    simp only [← Finset.sum_mul, c, compound_row_sum, ← Finset.mul_sum]
  have hswap := sum_swap_mul c (compound_symmetric hA) x
  change (∑ i, ∑ j, c i j * (x i - x j)^2) = 2 * (A.permanent * ∑ i, (x i)^2 -
    ∑ i, ∑ j, x i * c i j * x j)
  have hexp (i j : Fin 6) : c i j * (x i - x j)^2 =
      c i j * (x i)^2 + c i j * (x j)^2 - 2 * (x i * c i j * x j) := by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hswap, hsum]
  ring

theorem first_compound_nonnegative_entries (A : Matrix (Fin 6) (Fin 6) ℝ)
    (hA : A.IsSymm) (hc : ∀ i j, 0 ≤ bapatSunderFirstCompound A i j)
    (x : Fin 6 → ℝ) :
    (∑ i, ∑ j, x i * bapatSunderFirstCompound A i j * x j) ≤
      A.permanent * ∑ i, (x i)^2 := by
  have h : 0 ≤ ∑ i, ∑ j, bapatSunderFirstCompound A i j * (x i - x j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hc i j) (sq_nonneg _)
  rw [compound_laplacian A hA x] at h
  linarith

#print axioms compound_laplacian
#print axioms first_compound_nonnegative_entries
