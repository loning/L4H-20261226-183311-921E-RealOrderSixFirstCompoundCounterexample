import Mathlib
import Target

open scoped BigOperators

theorem permanent_expand_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    A.permanent =
      ∑ i, A i 0 * (A.submatrix i.succAbove (0 : Fin (n+2)).succAbove).permanent := by
  classical
  unfold Matrix.permanent
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm
    (fun π => ∏ j, A (π j) j), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.Perm.decomposeFin'_symm, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ,
    Fin.zero_succAbove, Matrix.submatrix_apply, Finset.mul_sum]

theorem permanent_expand_column {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (j : Fin (n + 2)) :
    A.permanent =
      ∑ i, A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  let π : Equiv.Perm (Fin (n + 2)) := Equiv.Perm.decomposeFin'Symm j 1
  have h := permanent_expand_zero (A.submatrix id π)
  rw [Matrix.permanent_permute_rows] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  have hc : π ∘ (0 : Fin (n+2)).succAbove = j.succAbove := by
    funext a
    simp [π]
  rw [Matrix.submatrix_submatrix, hc, Function.id_comp]
  simp [π]

theorem compound_row_sum (A : Matrix (Fin 6) (Fin 6) ℝ) (i : Fin 6) :
    (∑ j, bapatSunderFirstCompound A i j) = A.permanent := by
  have h := permanent_expand_column A.transpose i
  rw [Matrix.permanent_transpose] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  unfold bapatSunderFirstCompound
  rw [Matrix.of_apply, ← Matrix.permanent_transpose (A.submatrix i.succAbove j.succAbove),
    Matrix.transpose_submatrix]
  rfl

theorem compound_symmetric {A : Matrix (Fin 6) (Fin 6) ℝ} (h : A.IsSymm) :
    (bapatSunderFirstCompound A).IsSymm := by
  ext i j
  have ha : A j i = A i j := h.apply i j
  unfold bapatSunderFirstCompound
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, ha,
    ← Matrix.permanent_transpose (A.submatrix j.succAbove i.succAbove),
    Matrix.transpose_submatrix, h]

#print axioms compound_row_sum
#print axioms compound_symmetric
