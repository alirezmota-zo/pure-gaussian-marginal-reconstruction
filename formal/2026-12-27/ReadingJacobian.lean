import ReadingIndependence

/-!
# Rational Jacobian witnesses for the R11 reading families

Each row is a quotient of rational-coefficient chart polynomials. The
selected coordinate columns can differ for each family. A rational witness
transfers to every chart tuple algebraically independent over ℚ.
Formal development assisted by Astra (OpenAI Codex).
-/

set_option autoImplicit false
noncomputable section
namespace TinyGeneric
open MvPolynomial Matrix Finset

variable {σ ι : Type}

/-- Rational determinant readings on a chart, stored before any evaluation. -/
structure Reading (σ : Type) where
  num : MvPolynomial σ ℚ
  den : MvPolynomial σ ℚ

def Reading.value (f : Reading σ) (x : σ → ℝ) : ℝ :=
  aeval x f.num / aeval x f.den

/-- The numerator of the quotient rule. The row's denominator is squared. -/
def Reading.cleared (f : Reading σ) (j : σ) : MvPolynomial σ ℚ :=
  f.den * pderiv j f.num - f.num * pderiv j f.den

def clearedMatrix (F : ι → Reading σ) (col : ι → σ) :
    Matrix ι ι (MvPolynomial σ ℚ) :=
  Matrix.of fun i j => (F i).cleared (col j)

/-- A matrix of formal partial derivatives at the rational witness point. -/
def jacobianAt (F : ι → Reading σ) (col : ι → σ) (z : σ → ℚ) :
    Matrix ι ι ℚ :=
  Matrix.of fun i j => (aeval z (F i).den)⁻¹ ^ 2 * aeval z ((F i).cleared (col j))

theorem generic_nonzero (p : MvPolynomial σ ℚ) {x : σ → ℝ} {z : σ → ℚ}
    (hx : AlgebraicIndependent ℚ x) (hz : aeval z p ≠ 0) : aeval x p ≠ 0 := by
  intro h
  apply hz
  rw [algebraicIndependent_iff.mp hx p h, map_zero]

variable [Fintype σ]

theorem eval_coordinate [DecidableEq σ] {x : σ → ℝ} (d : Diff) (j : σ)
    (hd : ∀ i, d (x i) = if i = j then 1 else 0) (p : MvPolynomial σ ℚ)
    :
    d (aeval x p) = aeval x (pderiv j p) := by
  rw [eval_chain]
  simp [hd]

theorem Reading.derivative [DecidableEq σ] (f : Reading σ) {x : σ → ℝ} (d : Diff) (j : σ)
    (hd : ∀ i, d (x i) = if i = j then 1 else 0) :
    d (f.value x) = (aeval x f.den)⁻¹ ^ 2 * aeval x (f.cleared j) := by
  simp only [value,cleared,Derivation.leibniz_div,smul_eq_mul,map_sub,map_mul,
    eval_coordinate d j hd]

variable [Fintype ι] [DecidableEq ι]

/-- A single rational point can witness the denominators and a square
minor with row factors cleared. The conclusion is over every fully
independent real chart tuple. -/
theorem independent_of_cleared (F : ι → Reading σ) (col : ι → σ) (z : σ → ℚ)
    (hd : ∀ i, aeval z (F i).den ≠ 0)
    (hm : aeval z (clearedMatrix F col).det ≠ 0)
    {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (fun i => (F i).value x) := by
  classical
  have hn (i : ι) := generic_nonzero _ hx (hd i)
  have hdet := generic_nonzero _ hx hm
  rw [AlgHom.map_det] at hdet
  have hs (j : ι) := extend_deriv hx (fun i => if i = col j then 1 else 0)
  choose d he using hs
  apply independent_of_derivations _ d
  let w := fun i => (aeval x (F i).den)⁻¹ ^ 2
  have heq : Matrix.of (fun i j => d j ((F i).value x)) =
      diagonal w * (aeval x).mapMatrix (clearedMatrix F col) := by
    ext i j
    rw [Matrix.of_apply,diagonal_mul,(F i).derivative (d j) (col j) (he j)]
    rfl
  rw [heq,det_mul,det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (inv_ne_zero (hn i))) hdet

/-- A nonsingular minor of the actual quotient-rule Jacobian suffices. -/
theorem independent_of_jacobian (F : ι → Reading σ) (col : ι → σ) (z : σ → ℚ)
    (hd : ∀ i, aeval z (F i).den ≠ 0)
    (hm : (jacobianAt F col z).det ≠ 0)
    {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (fun i => (F i).value x) := by
  apply independent_of_cleared F col z hd _ hx
  let w := fun i => (aeval z (F i).den)⁻¹ ^ 2
  have heq : jacobianAt F col z = diagonal w * (aeval z).mapMatrix (clearedMatrix F col) := by
    ext i j
    rw [diagonal_mul]
    rfl
  rw [heq,det_mul] at hm
  rw [AlgHom.map_det]
  exact right_ne_zero_of_mul hm


/-- The rank program uses row-scaled derivatives of log determinants. The
rational matrix below is the formal derivative divided by the reading.
No logarithm in the field of rational functions is needed. -/
def logJacobianAt (F : ι → Reading σ) (col : ι → σ) (z : σ → ℚ) :
    Matrix ι ι ℚ :=
  Matrix.of fun i j =>
    jacobianAt F col z i j / (aeval z (F i).num / aeval z (F i).den)

theorem independent_of_log_jacobian (F : ι → Reading σ) (col : ι → σ) (z : σ → ℚ)
    (hd : ∀ i, aeval z (F i).den ≠ 0)
    (hn : ∀ i, aeval z (F i).num ≠ 0)
    (hm : (logJacobianAt F col z).det ≠ 0)
    {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x) :
    (∀ i, (F i).value x ≠ 0) ∧ AlgebraicIndependent ℚ (fun i => (F i).value x) := by
  refine ⟨fun i => div_ne_zero (generic_nonzero _ hx (hn i)) (generic_nonzero _ hx (hd i)), ?_⟩
  apply independent_of_jacobian F col z hd _ hx
  let w := fun i => (aeval z (F i).num / aeval z (F i).den)⁻¹
  have heq : logJacobianAt F col z = diagonal w * jacobianAt F col z := by
    ext i j
    rw [diagonal_mul,logJacobianAt,Matrix.of_apply,div_eq_mul_inv,mul_comm]
  rw [heq,det_mul] at hm
  exact right_ne_zero_of_mul hm

/-- Polynomial rows use the ordinary evaluated partial derivatives. -/
theorem independent_of_polynomial_minor (p : ι → MvPolynomial σ ℚ)
    (col : ι → σ) (z : σ → ℚ)
    (hm : (Matrix.of fun i j => aeval z (pderiv (col j) (p i))).det ≠ 0)
    {x : σ → ℝ} (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (fun i => aeval x (p i)) := by
  let F := fun i => Reading.mk (p i) 1
  have hd (i : ι) : aeval z (F i).den ≠ 0 := by simp [F]
  have he : jacobianAt F col z = Matrix.of fun i j => aeval z (pderiv (col j) (p i)) := by
    ext i j
    simp [jacobianAt,Reading.cleared,F]
  have h := independent_of_jacobian F col z hd (by rw [he]; exact hm) hx
  simpa only [F,Reading.value,map_one,div_one] using h

#print axioms generic_nonzero
#print axioms eval_coordinate
#print axioms Reading.derivative
#print axioms independent_of_cleared
#print axioms independent_of_jacobian
#print axioms independent_of_log_jacobian
#print axioms independent_of_polynomial_minor
end TinyGeneric
end
