import Nonnegative

open scoped BigOperators

private theorem switch_perm {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i * d i = 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of (fun i j => d i * A i j * d j)).permanent = A.permanent := by
  unfold Matrix.permanent
  apply Finset.sum_congr rfl
  intro π _
  simp only [Matrix.of_apply, Finset.prod_mul_distrib, Equiv.prod_comp]
  calc
    (∏ i, d i) * (∏ i, A (π i) i) * ∏ i, d i =
        ((∏ i, d i) * ∏ i, d i) * ∏ i, A (π i) i := by ring
    _ = ∏ i, A (π i) i := by rw [← Finset.prod_mul_distrib]; simp [hd]

theorem switch_compound (d : Fin 6 → ℝ) (hd : ∀ i, d i * d i = 1)
    (A : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) :
    bapatSunderFirstCompound (Matrix.of (fun i j => d i * A i j * d j)) i j =
      bapatSunderFirstCompound A i j := by
  unfold bapatSunderFirstCompound
  simp only [Matrix.of_apply]
  let m := A.submatrix i.succAbove j.succAbove
  change d i * A i j * d j *
      (Matrix.of (fun a b => d (i.succAbove a) * m a b * d (j.succAbove b))).permanent =
        A i j * m.permanent
  have h :
      (Matrix.of (fun a b => d (i.succAbove a) * m a b * d (j.succAbove b))).permanent =
        (∏ k, d (i.succAbove k)) * m.permanent * ∏ k, d (j.succAbove k) := by
    simp only [Matrix.permanent, Matrix.of_apply, Finset.prod_mul_distrib,
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro π _
    rw [Equiv.prod_comp π (fun k => d (i.succAbove k))]
  rw [h]
  calc
    _ = (d i * ∏ k, d (i.succAbove k)) * (d j * ∏ k, d (j.succAbove k)) *
        (A i j * m.permanent) := by ring
    _ = (∏ k, d k) * (∏ k, d k) * (A i j * m.permanent) := by
          rw [← Fin.prod_univ_succAbove d i, ← Fin.prod_univ_succAbove d j]
    _ = A i j * m.permanent := by rw [← Finset.prod_mul_distrib]; simp [hd]

theorem witness_not_switchable (A : Matrix (Fin 6) (Fin 6) ℝ)
    (hA : A.PosSemidef) (x : Fin 6 → ℝ)
    (hx : A.permanent * (∑ i, (x i)^2) <
      ∑ i, ∑ j, x i * bapatSunderFirstCompound A i j * x j)
    (d : Fin 6 → ℝ) (hd : ∀ i, d i * d i = 1) :
    ∃ i j, d i * A i j * d j < 0 := by
  let B := Matrix.of (fun i j => d i * A i j * d j)
  by_contra! h
  have hB : B.IsSymm := by
    ext i j
    have hSym := (Matrix.isHermitian_iff_isSymm.mp hA.1).apply i j
    change d j * A j i * d i = d i * A i j * d j
    rw [hSym]
    ring
  have hf := first_compound_nonnegative_entries B hB (nonnegative_matrix_compound B h) x
  simp only [B, switch_compound d hd, switch_perm d hd] at hf
  exact (not_lt_of_ge hf) hx

#print axioms switch_compound
#print axioms witness_not_switchable
