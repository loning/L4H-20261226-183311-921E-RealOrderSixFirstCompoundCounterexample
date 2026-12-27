import Mathlib
import Target

open Matrix
open scoped BigOperators

def frameZ : Matrix (Fin 3) (Fin 6) ℤ :=
  !![36, 36, 36, -1, 1, 0;
     1, -1, 0, 36, 36, 36;
     -3, -3, 6, -3, -3, 6]

def matrixZ : Matrix (Fin 6) (Fin 6) ℤ := frameZ.transpose * frameZ

def compoundZ (i j : Fin 6) : ℤ :=
  matrixZ i j * (matrixZ.submatrix i.succAbove j.succAbove).permanent

theorem permanentZ : matrixZ.permanent = 170632390400000514432 := by decide +kernel

theorem first_entryZ : compoundZ 0 0 = 57608740307632647168 := by decide +kernel

def controlFirstCompoundTable : Matrix (Fin 6) (Fin 6) ℤ := !![
  57608740307632647168, 57339018462323598336, 55684152197748533952, -1358404556544, 426757375795968, 54033324495552;
  57339018462323598336, 57608735595338575872, 55684158730877172672, 350931766526208, -1358404556544, 128038099197888;
  55684152197748533952, 55684158730877172672, 59263921086673603392, 128038099197888, 54033324495552, -23686722489024;
  -1358404556544, 350931766526208, 128038099197888, 57608735595338575872, 57339018462323598336, 55684158730877172672;
  426757375795968, -1358404556544, 54033324495552, 57339018462323598336, 57608740307632647168, 55684152197748533952;
  54033324495552, 128038099197888, -23686722489024, 55684158730877172672, 55684152197748533952, 59263921086673603392]


private theorem cell00 : compoundZ 0 0 = controlFirstCompoundTable 0 0 := by decide +kernel
private theorem cell01 : compoundZ 0 1 = controlFirstCompoundTable 0 1 := by decide +kernel
private theorem cell02 : compoundZ 0 2 = controlFirstCompoundTable 0 2 := by decide +kernel
private theorem cell03 : compoundZ 0 3 = controlFirstCompoundTable 0 3 := by decide +kernel
private theorem cell04 : compoundZ 0 4 = controlFirstCompoundTable 0 4 := by decide +kernel
private theorem cell05 : compoundZ 0 5 = controlFirstCompoundTable 0 5 := by decide +kernel
private theorem cell10 : compoundZ 1 0 = controlFirstCompoundTable 1 0 := by decide +kernel
private theorem cell11 : compoundZ 1 1 = controlFirstCompoundTable 1 1 := by decide +kernel
private theorem cell12 : compoundZ 1 2 = controlFirstCompoundTable 1 2 := by decide +kernel
private theorem cell13 : compoundZ 1 3 = controlFirstCompoundTable 1 3 := by decide +kernel
private theorem cell14 : compoundZ 1 4 = controlFirstCompoundTable 1 4 := by decide +kernel
private theorem cell15 : compoundZ 1 5 = controlFirstCompoundTable 1 5 := by decide +kernel
private theorem cell20 : compoundZ 2 0 = controlFirstCompoundTable 2 0 := by decide +kernel
private theorem cell21 : compoundZ 2 1 = controlFirstCompoundTable 2 1 := by decide +kernel
private theorem cell22 : compoundZ 2 2 = controlFirstCompoundTable 2 2 := by decide +kernel
private theorem cell23 : compoundZ 2 3 = controlFirstCompoundTable 2 3 := by decide +kernel
private theorem cell24 : compoundZ 2 4 = controlFirstCompoundTable 2 4 := by decide +kernel
private theorem cell25 : compoundZ 2 5 = controlFirstCompoundTable 2 5 := by decide +kernel
private theorem cell30 : compoundZ 3 0 = controlFirstCompoundTable 3 0 := by decide +kernel
private theorem cell31 : compoundZ 3 1 = controlFirstCompoundTable 3 1 := by decide +kernel
private theorem cell32 : compoundZ 3 2 = controlFirstCompoundTable 3 2 := by decide +kernel
private theorem cell33 : compoundZ 3 3 = controlFirstCompoundTable 3 3 := by decide +kernel
private theorem cell34 : compoundZ 3 4 = controlFirstCompoundTable 3 4 := by decide +kernel
private theorem cell35 : compoundZ 3 5 = controlFirstCompoundTable 3 5 := by decide +kernel
private theorem cell40 : compoundZ 4 0 = controlFirstCompoundTable 4 0 := by decide +kernel
private theorem cell41 : compoundZ 4 1 = controlFirstCompoundTable 4 1 := by decide +kernel
private theorem cell42 : compoundZ 4 2 = controlFirstCompoundTable 4 2 := by decide +kernel
private theorem cell43 : compoundZ 4 3 = controlFirstCompoundTable 4 3 := by decide +kernel
private theorem cell44 : compoundZ 4 4 = controlFirstCompoundTable 4 4 := by decide +kernel
private theorem cell45 : compoundZ 4 5 = controlFirstCompoundTable 4 5 := by decide +kernel
private theorem cell50 : compoundZ 5 0 = controlFirstCompoundTable 5 0 := by decide +kernel
private theorem cell51 : compoundZ 5 1 = controlFirstCompoundTable 5 1 := by decide +kernel
private theorem cell52 : compoundZ 5 2 = controlFirstCompoundTable 5 2 := by decide +kernel
private theorem cell53 : compoundZ 5 3 = controlFirstCompoundTable 5 3 := by decide +kernel
private theorem cell54 : compoundZ 5 4 = controlFirstCompoundTable 5 4 := by decide +kernel
private theorem cell55 : compoundZ 5 5 = controlFirstCompoundTable 5 5 := by decide +kernel

theorem exact_compoundZ : ∀ i j, compoundZ i j = controlFirstCompoundTable i j := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact cell00
  · exact cell01
  · exact cell02
  · exact cell03
  · exact cell04
  · exact cell05
  · exact cell10
  · exact cell11
  · exact cell12
  · exact cell13
  · exact cell14
  · exact cell15
  · exact cell20
  · exact cell21
  · exact cell22
  · exact cell23
  · exact cell24
  · exact cell25
  · exact cell30
  · exact cell31
  · exact cell32
  · exact cell33
  · exact cell34
  · exact cell35
  · exact cell40
  · exact cell41
  · exact cell42
  · exact cell43
  · exact cell44
  · exact cell45
  · exact cell50
  · exact cell51
  · exact cell52
  · exact cell53
  · exact cell54
  · exact cell55

noncomputable def frameR : Matrix (Fin 3) (Fin 6) ℝ :=
  frameZ.map Int.cast

noncomputable def matrixR : Matrix (Fin 6) (Fin 6) ℝ :=
  frameR.transpose * frameR

theorem control_psd : matrixR.PosSemidef := by
  simpa [matrixR] using posSemidef_conjTranspose_mul_self frameR

private theorem int_cast_permanent {n : Type*} [Fintype n] [DecidableEq n] (m : Matrix n n ℤ) :
    (m.permanent : ℝ) = (m.map Int.cast).permanent := by
  simp [Matrix.permanent, Int.cast_sum, Int.cast_prod]

private theorem matrixR_cast (i j : Fin 6) : matrixR i j = (matrixZ i j : ℝ) := by
  simp [matrixR, matrixZ, frameR, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem control_permanent : matrixR.permanent = 170632390400000514432 := by
  have hmat : matrixR = matrixZ.map Int.cast := by ext i j; exact matrixR_cast i j
  rw [hmat, ← int_cast_permanent, permanentZ]
  norm_num


theorem control_compound (i j : Fin 6) :
    bapatSunderFirstCompound matrixR i j = (controlFirstCompoundTable i j : ℝ) := by
  have hmat : matrixR.submatrix i.succAbove j.succAbove =
      (matrixZ.submatrix i.succAbove j.succAbove).map Int.cast := by
    ext u v
    exact matrixR_cast _ _
  rw [← exact_compoundZ]
  change matrixR i j * (matrixR.submatrix i.succAbove j.succAbove).permanent =
      (compoundZ i j : ℝ)
  rw [hmat, ← int_cast_permanent, matrixR_cast]
  exact (Int.cast_mul _ _).symm

#print axioms exact_compoundZ
#print axioms control_compound
