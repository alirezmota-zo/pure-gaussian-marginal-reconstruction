import R11Readings
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Principal determinants of the R11 rational chart

The coordinates are ordered by mode and then quadrature, as in
Orbit.full and Orbit.dets in the original R11 Observable module.
The real chart is the four-block expansion of the formula in Tiny Subsystems.
Formal development assisted by Astra (OpenAI Codex).
-/

set_option autoImplicit false
noncomputable section
namespace TinyGeneric
open Matrix MvPolynomial

variable {σ ι R S : Type}

/-- Block assembly in mode-major order. -/
def blocks (A B D E : Matrix ι ι R) : Matrix (ι × Fin 2) (ι × Fin 2) R :=
  Matrix.of fun i j => if i.2 = 0 then
    (if j.2 = 0 then A i.1 j.1 else B i.1 j.1)
  else (if j.2 = 0 then D i.1 j.1 else E i.1 j.1)

/-- Both quadratures of every selected mode enter the principal submatrix. -/
def subsystem (s : Cuts ι) (M : Matrix (ι × Fin 2) (ι × Fin 2) R) :
    Matrix (s.val × Fin 2) (s.val × Fin 2) R :=
  M.submatrix (fun i => (i.1.val,i.2)) (fun i => (i.1.val,i.2))

variable [Fintype ι] [DecidableEq ι]

def chart (X C : Matrix ι ι ℝ) : Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  blocks X⁻¹ (X⁻¹ * C) (C * X⁻¹) (C * X⁻¹ * C + X)

def chartNum [CommRing R] (X C : Matrix ι ι R) : Matrix (ι × Fin 2) (ι × Fin 2) R :=
  blocks X.adjugate (X.adjugate * C) (C * X.adjugate)
    (C * X.adjugate * C + X.det • X)

theorem map_chartNum [CommRing R] [CommRing S] (f : R →+* S) (X C : Matrix ι ι R) :
    f.mapMatrix (chartNum X C) = chartNum (f.mapMatrix X) (f.mapMatrix C) := by
  have hs : f.mapMatrix (X.det • X) = (f.mapMatrix X).det • f.mapMatrix X := by
    rw [← RingHom.map_det]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  have hb (A B D E : Matrix ι ι R) :
      f.mapMatrix (blocks A B D E) =
        blocks (f.mapMatrix A) (f.mapMatrix B) (f.mapMatrix D) (f.mapMatrix E) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, blocks, Matrix.of_apply, apply_ite f]
  simp only [chartNum,hb,map_add,map_mul,hs,RingHom.map_adjugate]

theorem chartNum_eq (X C : Matrix ι ι ℝ) (h : X.det ≠ 0) :
    chartNum X C = X.det • chart X C := by
  have ha : X.adjugate = X.det • X⁻¹ := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_smul,mul_inv_cancel₀ h,one_smul]
  rw [chartNum,ha,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,← smul_add,chart]
  ext i j
  simp only [blocks,Matrix.smul_apply,Matrix.of_apply]
  split_ifs <;> rfl

/-- Integer polynomials for the two matrices can share coordinates, in
particular for the symmetric chart. The degree of the denominator in det X
is the dimension of the quadrature submatrix. -/
def chartRow (X C : Matrix ι ι (MvPolynomial σ ℤ)) (s : Cuts ι) : IntegralRow σ :=
  ⟨(subsystem s (chartNum X C)).det, X.det ^ (2 * s.val.card)⟩

theorem subsystem_det (X C : Matrix ι ι ℝ) (h : X.det ≠ 0) (s : Cuts ι) :
    (subsystem s (chartNum X C)).det =
      X.det ^ (2 * s.val.card) * (subsystem s (chart X C)).det := by
  have he : subsystem s (chartNum X C) = X.det • subsystem s (chart X C) := by
    rw [chartNum_eq X C h]
    rfl
  rw [he,Matrix.det_smul,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.mul_comm]

def atPoint (x : σ → ℝ) : MvPolynomial σ ℤ →+* ℝ := (aeval x).toRingHom

theorem chart_value (X C : Matrix ι ι (MvPolynomial σ ℤ)) (x : σ → ℝ)
    (h : ((atPoint x).mapMatrix X).det ≠ 0) (s : Cuts ι) :
    (chartRow X C s).rational.value x =
      (subsystem s (chart ((atPoint x).mapMatrix X) ((atPoint x).mapMatrix C))).det := by
  let e := atPoint x
  have he (M : Matrix (ι × Fin 2) (ι × Fin 2) (MvPolynomial σ ℤ)) :
      e.mapMatrix (subsystem s M) = subsystem s (e.mapMatrix M) := rfl
  simp only [Reading.value,IntegralRow.rational,chartRow,aeval_map_algebraMap]
  change e (subsystem s (chartNum X C)).det / e (X.det ^ (2 * s.val.card)) = _
  rw [RingHom.map_det,he,map_chartNum,map_pow,RingHom.map_det,subsystem_det _ _ h]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ h)

/-- Masked determinant readings, with zero for an unmeasured cut, as in
Orbit.readings in the archived Criterion module. -/
def measured (keep : Cuts ι → Bool) (X C : Matrix ι ι ℝ) : Data ι :=
  fun s => if keep s then (subsystem s (chart X C)).det else 0

/-- A singleton witness forces the chart denominator to be nonzero
at an independent point. No second witness for det X is needed. -/
theorem chart_nonsingular [Nonempty ι] (X C : Matrix ι ι (MvPolynomial σ ℤ))
    {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x)
    (hs : Witness (fun i => (chartRow X C (tiny i)).rational)) :
    ((atPoint x).mapMatrix X).det ≠ 0 := by
  obtain ⟨_,z,hd,_⟩ := hs
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := generic_nonzero _ hx (hd i)
  simp only [IntegralRow.rational,chartRow,aeval_map_algebraMap,tiny,
    Finset.card_singleton,mul_one] at h
  change atPoint x (X.det ^ 2) ≠ 0 at h
  rw [map_pow,RingHom.map_det] at h
  intro hz
  exact h (by rw [hz,zero_pow (by decide : 2 ≠ 0)])

theorem chart_lower [Fintype σ] [Nonempty ι] (X C : Matrix ι ι (MvPolynomial σ ℤ))
    {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x)
    (keep : Cuts ι → Bool)
    (hr : RankTests keep (fun s => (chartRow X C s).rational)) :
    LowerBounds (measured keep ((atPoint x).mapMatrix X) ((atPoint x).mapMatrix C)) := by
  have h := chart_nonsingular X C hx hr.2.1
  apply rank_to_lower hx _ hr
  intro s hs
  rw [measured,ite_eq_left hs,chart_value X C x h]

#print axioms map_chartNum
#print axioms chartNum_eq
#print axioms subsystem_det
#print axioms chart_value
#print axioms chart_nonsingular
#print axioms chart_lower
end TinyGeneric
end
