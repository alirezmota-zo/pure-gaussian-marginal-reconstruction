import ReadingJacobian

/-!
# Reduction of an integer chart point in the R11 rank test

The rank program evaluates logarithmic rows in a prime field. On an
integer polynomial presentation a nonsingular selected matrix over the
field certifies the corresponding cleared minor over the rationals.
Formal development assisted by Astra (OpenAI Codex).
-/

set_option autoImplicit false
noncomputable section
namespace TinyGeneric
open MvPolynomial Matrix

variable {σ ι : Type}

/-- The transfer to a logarithmic Jacobian uses integral polynomials,
as obtained after clearing constant rational denominators. -/
structure IntegralRow (σ : Type) where
  num : MvPolynomial σ ℤ
  den : MvPolynomial σ ℤ

def IntegralRow.rational (p : IntegralRow σ) : Reading σ :=
  ⟨MvPolynomial.map (algebraMap ℤ ℚ) p.num, MvPolynomial.map (algebraMap ℤ ℚ) p.den⟩

def integralMatrix (F : ι → IntegralRow σ) (col : ι → σ) :
    Matrix ι ι (MvPolynomial σ ℤ) :=
  Matrix.of fun i j =>
    (F i).den * pderiv (col j) (F i).num - (F i).num * pderiv (col j) (F i).den

theorem rational_matrix [Fintype ι] [DecidableEq ι] (F : ι → IntegralRow σ) (col : ι → σ) :
    (MvPolynomial.map (algebraMap ℤ ℚ)).mapMatrix (integralMatrix F col) =
      clearedMatrix (fun i => (F i).rational) col := by
  ext i j : 1
  change MvPolynomial.map (algebraMap ℤ ℚ) ((integralMatrix F col) i j) = _
  simp only [integralMatrix,clearedMatrix,Matrix.of_apply,IntegralRow.rational,Reading.cleared,
    map_sub,map_mul,pderiv_map]

variable {K : Type} [Field K]

/-- A nonzero integer polynomial value modulo the field characteristic
cannot lift to zero over ℚ. -/
theorem lift_value (z : σ → ℤ) (p : MvPolynomial σ ℤ)
    (hm : aeval (algebraMap ℤ K ∘ z) p ≠ 0) :
    aeval (algebraMap ℤ ℚ ∘ z) (MvPolynomial.map (algebraMap ℤ ℚ) p) ≠ 0 := by
  have hK : aeval (algebraMap ℤ K ∘ z) p = algebraMap ℤ K (eval z p) :=
    (eval₂_comp (algebraMap ℤ K) z p).symm
  have hQ : aeval (algebraMap ℤ ℚ ∘ z) (MvPolynomial.map (algebraMap ℤ ℚ) p) =
      algebraMap ℤ ℚ (eval z p) := by
    rw [aeval_eq_eval,eval_map,← eval₂_comp]
  rw [hQ]
  intro hz
  have he : eval z p = 0 := (FaithfulSMul.algebraMap_injective ℤ ℚ) (hz.trans (map_zero _).symm)
  exact hm (by rw [hK,he,map_zero])

/-- Entrywise formal logarithmic derivative (D ∂N − N ∂D)/(ND).
This is an algebraic expression and uses no logarithm in the residue field. -/
def modularLog (F : ι → IntegralRow σ) (col : ι → σ) (v : σ → K) :
    Matrix ι ι K :=
  Matrix.of fun i j => aeval v (integralMatrix F col i j) /
    (aeval v (F i).num * aeval v (F i).den)

variable [Fintype ι] [DecidableEq ι]

theorem modular_minor (F : ι → IntegralRow σ) (col : ι → σ) (v : σ → K)
    (hm : (modularLog F col v).det ≠ 0) :
    aeval v (integralMatrix F col).det ≠ 0 := by
  let w := fun i => (aeval v (F i).num * aeval v (F i).den)⁻¹
  have he : modularLog F col v = diagonal w * (aeval v).mapMatrix (integralMatrix F col) := by
    ext i j
    rw [diagonal_mul, modularLog, Matrix.of_apply, div_eq_mul_inv, mul_comm]
    rfl
  rw [he,det_mul] at hm
  rw [AlgHom.map_det]
  exact right_ne_zero_of_mul hm

/-- Certificate rows are allowed to use a different point and different
columns for each family. -/
def Witness (F : ι → Reading σ) : Prop :=
  ∃ (col : ι → σ) (z : σ → ℚ), (∀ i, aeval z (F i).den ≠ 0) ∧
    aeval z (clearedMatrix F col).det ≠ 0

theorem modular_witness (F : ι → IntegralRow σ) (col : ι → σ) (z : σ → ℤ)
    (hd : ∀ i, aeval (algebraMap ℤ K ∘ z) (F i).den ≠ 0)
    (hm : (modularLog F col (algebraMap ℤ K ∘ z)).det ≠ 0) :
    Witness (fun i => (F i).rational) := by
  refine ⟨col,algebraMap ℤ ℚ ∘ z,fun i => lift_value z _ (hd i),?_⟩
  have ht := lift_value z _ (modular_minor F col _ hm)
  rw [RingHom.map_det, rational_matrix] at ht
  exact ht

theorem rational_witness (F : ι → Reading σ) (col : ι → σ) (z : σ → ℚ)
    (hd : ∀ i, aeval z (F i).den ≠ 0)
    (hm : (jacobianAt F col z).det ≠ 0) : Witness F := by
  refine ⟨col,z,hd,?_⟩
  let w := fun i => (aeval z (F i).den)⁻¹ ^ 2
  have he : jacobianAt F col z = diagonal w * (aeval z).mapMatrix (clearedMatrix F col) := by
    ext i j
    rw [diagonal_mul]
    rfl
  rw [he,det_mul] at hm
  rw [AlgHom.map_det]
  exact right_ne_zero_of_mul hm

variable [Fintype σ]

theorem Witness.independent {F : ι → Reading σ} (w : Witness F)
    {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (fun i => (F i).value x) := by
  obtain ⟨col,z,hd,hm⟩ := w
  exact independent_of_cleared F col z hd hm hx

#print axioms rational_matrix
#print axioms lift_value
#print axioms modular_minor
#print axioms modular_witness
#print axioms rational_witness
#print axioms Witness.independent
end TinyGeneric
end
