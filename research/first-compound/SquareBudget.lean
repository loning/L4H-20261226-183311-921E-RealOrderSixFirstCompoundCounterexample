import Mathlib

private theorem path_cost (a b c : ℝ) :
    (a - c)^2 ≤ 2 * (a - b)^2 + 2 * (b - c)^2 := by
  nlinarith [sq_nonneg (a - 2*b + c)]

theorem control_edge_cost (x : Fin 6 → ℝ) :
    0 ≤
     57339018462323598336 * (x 0 - x 1)^2 +
     55684152197748533952 * (x 0 - x 2)^2 -
      1358404556544 * (x 0 - x 3)^2 +
      426757375795968 * (x 0 - x 4)^2 +
      54033324495552 * (x 0 - x 5)^2 +
      55684158730877172672 * (x 1 - x 2)^2 +
      350931766526208 * (x 1 - x 3)^2 -
      1358404556544 * (x 1 - x 4)^2 +
      128038099197888 * (x 1 - x 5)^2 +
      128038099197888 * (x 2 - x 3)^2 +
      54033324495552 * (x 2 - x 4)^2 -
      23686722489024 * (x 2 - x 5)^2 +
      57339018462323598336 * (x 3 - x 4)^2 +
      55684158730877172672 * (x 3 - x 5)^2 +
      55684152197748533952 * (x 4 - x 5)^2 := by
  have h03 := path_cost (x 0) (x 4) (x 3)
  have h14 := path_cost (x 1) (x 3) (x 4)
  have h25 := path_cost (x 2) (x 3) (x 5)
  have reverse34 : (x 4 - x 3)^2 = (x 3 - x 4)^2 := by ring
  rw [reverse34] at h03
  linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 0 - x 4),
    sq_nonneg (x 0 - x 5), sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - x 3),
    sq_nonneg (x 1 - x 5), sq_nonneg (x 2 - x 3), sq_nonneg (x 2 - x 4),
    sq_nonneg (x 3 - x 4), sq_nonneg (x 3 - x 5), sq_nonneg (x 4 - x 5)]

#print axioms control_edge_cost
