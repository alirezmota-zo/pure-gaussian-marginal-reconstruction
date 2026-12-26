import CayleyPrincipal

namespace TinyGaussian
open Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def inclusion (s : Finset I) : Matrix I s ℝ :=
  fun i j => if i = j.val then 1 else 0

theorem inclusion_compression (s : Finset I) (M : Matrix I I ℝ) :
    (inclusion s).transpose * M * inclusion s = M.submatrix Subtype.val Subtype.val := by
  classical
  have h1 : (inclusion s).transpose * M = M.submatrix Subtype.val id := by
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply, inclusion, Matrix.submatrix_apply,
      Finset.sum_ite_eq']
  rw [h1]
  ext i j
  simp [Matrix.mul_apply, inclusion, Matrix.submatrix_apply]

theorem inclusion_isometric (s : Finset I) :
    (inclusion s).transpose * inclusion s = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.val]
  · by_cases h : i=j
    · subst j
      simp [inclusion]
    · have hn : i.val≠j.val := fun he => h (Subtype.ext he)
      simp [inclusion, h, hn]
  · intro k _ hk
    simp [inclusion, hk]
  · simp

omit [Fintype I] in
theorem inclusion_projector (s : Finset I) :
    inclusion s * (inclusion s).transpose =
      Matrix.diagonal (fun i => if i ∈ s then (1:ℝ) else 0) := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : i = j
  · subst j
    by_cases hs : i ∈ s
    · rw [Finset.sum_eq_single (⟨i,hs⟩ : s)]
      · simp [inclusion, hs]
      · intro k _ hk
        have hn : i≠k.val := fun he => hk (Subtype.ext he.symm)
        simp [inclusion,hn]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hs]
      · intro k _
        have hn : i≠k.val := fun he => hs (he.symm ▸ k.property)
        simp [inclusion,hn]
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro k _
      by_cases hi : i = k.val
      · have hj : j ≠ k.val := fun he=>h (hi.trans he.symm)
        simp [inclusion,hi,hj]
      · simp [inclusion,hi]

theorem cayley_actual_principal_det (M : Matrix I I ℝ) (s : Finset I)
    (hM : IsUnit M.det) :
    (-1:ℝ)^s.card * (((2:ℝ) • M⁻¹ - 1).submatrix
      (Subtype.val : s → I) (Subtype.val : s → I)).det * M.det =
      (M - (2:ℝ) • Matrix.diagonal (fun i => if i ∈ s then (1:ℝ) else 0)).det := by
  have h := cayley_compressed_det M (inclusion s) hM (inclusion_isometric s)
  rw [inclusion_compression, inclusion_projector, Matrix.det_neg] at h
  simpa using h

#print axioms inclusion_compression
#print axioms inclusion_projector
#print axioms cayley_actual_principal_det
end
end TinyGaussian
