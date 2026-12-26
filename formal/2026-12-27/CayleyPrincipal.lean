import Mathlib

namespace TinyGaussian
open Matrix
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Exact determinant ratio of the compression of (2 M⁻¹−1)
to an isometric coordinate injection. -/
theorem cayley_compressed_det (M : Matrix I I ℝ) (E : Matrix I J ℝ)
    (hM : IsUnit M.det) (hE : E.transpose * E = 1) :
    (-(E.transpose * ((2:ℝ) • M⁻¹ - 1) * E : Matrix J J ℝ)).det * M.det =
      (M - (2:ℝ) • (E * E.transpose)).det := by
  have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hx : -(E.transpose * ((2:ℝ) • M⁻¹ - 1) * E : Matrix J J ℝ) =
      1 - E.transpose * ((2:ℝ) • (M⁻¹ * E)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, hE, neg_sub, Matrix.mul_smul]
  have h2 : M * (1 - ((2:ℝ) • (M⁻¹ * E)) * E.transpose) =
      M - (2:ℝ) • (E * E.transpose) := by
    rw [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  calc
    _ = (1 - E.transpose * ((2:ℝ) • (M⁻¹ * E))).det * M.det := by rw [hx]
    _ = (1 - ((2:ℝ) • (M⁻¹ * E)) * E.transpose).det * M.det := by
      rw [Matrix.det_one_sub_mul_comm]
    _ = (M * (1 - ((2:ℝ) • (M⁻¹ * E)) * E.transpose)).det := by rw [Matrix.det_mul, mul_comm]
    _ = _ := congrArg Matrix.det h2

#print axioms cayley_compressed_det

end
end TinyGaussian
