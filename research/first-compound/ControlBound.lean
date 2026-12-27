import SeparateControl
import Laplacian
import SquareBudget

open scoped BigOperators
open Matrix

private theorem double_sum (c : Matrix (Fin 6) (Fin 6) ℝ) (x : Fin 6 → ℝ)
    (h : c.IsSymm) :
    (∑ i, ∑ j, c i j * (x i - x j)^2) =
      2 * (∑ i, ∑ j ∈ Finset.Ioi i, c i j * (x i - x j)^2) := by
  let f : Fin 6 → Fin 6 → ℝ := fun i j => c i j * (x i - x j)^2
  have hsym : ∀ i j, f j i = f i j := by
    intro i j
    rw [show f j i = c j i * (x j - x i)^2 from rfl, h.apply i j]
    unfold f
    ring
  have hdiag : ∀ i, f i i = 0 := by intro i; simp [f]
  have hsplit (i : Fin 6) : (∑ j, f i j) =
      (∑ j ∈ Finset.Ioi i, f i j) + ∑ j ∈ Finset.Iio i, f i j := by
    classical
    rw [← Finset.sum_union (Finset.disjoint_left.mpr
      (by intro j hhi hlo; exact (lt_asymm (Finset.mem_Ioi.mp hhi) (Finset.mem_Iio.mp hlo))))]
    have heq : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
        Finset.mem_univ, and_true]
      omega
    rw [heq, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag, add_zero]
  have hswap : (∑ i, ∑ j ∈ Finset.Iio i, f i j) =
       ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
    rw [show (∑ i, ∑ j ∈ Finset.Iio i, f i j) =
      ∑ i, ∑ j, if j < i then f i j else 0 by
        simp only [← Finset.filter_gt_eq_Iio, Finset.sum_filter]]
    rw [show (∑ i, ∑ j ∈ Finset.Ioi i, f i j) =
      ∑ i, ∑ j, if i < j then f i j else 0 by
        simp only [← Finset.filter_lt_eq_Ioi, Finset.sum_filter]]
    rw [Finset.sum_comm]
    simp_rw [hsym]
  change (∑ i, ∑ j, f i j) = _
  simp_rw [hsplit, Finset.sum_add_distrib, hswap]
  ring

theorem control_first_compound_bound (x : Fin 6 → ℝ) :
    (∑ i, ∑ j, x i * bapatSunderFirstCompound matrixR i j * x j) ≤
      matrixR.permanent * ∑ i, (x i)^2 := by
  have hA := Matrix.isHermitian_iff_isSymm.mp control_psd.1
  have he := compound_laplacian matrixR hA x
  rw [double_sum _ x (compound_symmetric hA)] at he
  suffices hn : 0 ≤ (∑ i, ∑ j ∈ Finset.Ioi i,
      bapatSunderFirstCompound matrixR i j * (x i - x j)^2) by linarith
  simp_rw [control_compound]
  norm_num [Fin.sum_univ_succ, controlFirstCompoundTable]
  linarith only [control_edge_cost x]

#print axioms control_first_compound_bound
