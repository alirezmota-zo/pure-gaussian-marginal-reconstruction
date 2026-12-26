import ChartDerivations
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Ring

/-!
# The independence step for the R11 reading rows

At a real tuple, a nonsingular square matrix of rational field derivations
on the readings excludes every polynomial relation over the rationals.
The proof differentiates a relation and descends on total degree.
Formal development assisted by Astra (OpenAI Codex).
-/

set_option autoImplicit false
noncomputable section
namespace TinyGeneric
open MvPolynomial Matrix Finset
open scoped Matrix

variable {ι : Type}

/-- Differentiating a nonconstant polynomial lowers its total degree.
The zero derivative is included. -/
theorem degree_bound (p : MvPolynomial ι ℚ) (i : ι) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  apply Finset.sup_le
  intro m hm
  have he : m + Finsupp.single i 1 ∈ p.support := by
    apply MvPolynomial.mem_support_iff.mpr
    intro hz
    exact MvPolynomial.mem_support_iff.mp hm (by rw [coeff_pderiv,hz,zero_mul])
  have ht := le_totalDegree he
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at ht
  exact Nat.le_sub_one_of_lt ht

theorem constant_of_zero_derivatives (p : MvPolynomial ι ℚ)
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  apply totalDegree_eq_zero_iff_eq_C.mp
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro m hm
  have hz : m = 0 := by
    ext i
    change m i = 0
    by_contra hn
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    let s := m - Finsupp.single i 1
    have he : s + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
    have hc : (pderiv i p).coeff s = 0 := by simp [h]
    rw [coeff_pderiv, he] at hc
    exact MvPolynomial.mem_support_iff.mp hm
      ((mul_eq_zero.mp hc).resolve_right (by positivity))
  simp [hz]

variable [Fintype ι]

/-- Chain rule for the actual evaluated multivariate polynomial. -/
theorem eval_chain (d : Diff) (y : ι → ℝ) (p : MvPolynomial ι ℚ) :
    d (aeval y p) = ∑ i, aeval y (pderiv i p) * d (y i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero, zero_mul,
      sum_const_zero]
  | add p q hp hq =>
    simp only [map_add,hp,hq,add_mul,sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,hp,map_add,add_mul,
      sum_add_distrib, mul_assoc, ← mul_sum]
    simp [pderiv_X,Pi.single_apply]

omit [Fintype ι] in
/-- If all vanished relations have vanishing gradient, there are no
nonzero relations. Algebraic independence here is over ℚ. -/
theorem independent_of_gradient (y : ι → ℝ)
    (hg : ∀ p : MvPolynomial ι ℚ, aeval y p = 0 → ∀ i, aeval y (pderiv i p) = 0) :
    AlgebraicIndependent ℚ y := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  generalize hd : p.totalDegree = n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have he : p = C (p.coeff 0) := by
      by_cases hzero : n = 0
      · exact totalDegree_eq_zero_iff_eq_C.mp (hd.trans hzero)
      apply constant_of_zero_derivatives
      intro i
      have ht := degree_bound p i
      exact ih _ (by rw [hd] at ht; omega) _ (hg p hp i) rfl
    rw [he,aeval_C] at hp
    have hz : p.coeff 0 = 0 := (algebraMap ℚ ℝ).injective (hp.trans (map_zero _).symm)
    rw [he,hz,map_zero]

variable [DecidableEq ι]

/-- The columns are derivations on the real field, evaluated at the entries
of the chosen row family. -/
theorem independent_of_derivations (y : ι → ℝ) (d : ι → Diff)
    (h : (Matrix.of (fun i j => d j (y i))).det ≠ 0) :
    AlgebraicIndependent ℚ y := by
  apply independent_of_gradient
  intro p hp
  let v (i : ι) := aeval y (pderiv i p)
  have he : v ᵥ* (Matrix.of (fun i j => d j (y i))) = 0 := by
    funext j
    change (∑ i, aeval y (pderiv i p) * d j (y i)) = 0
    rw [← eval_chain, hp, map_zero]
  exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero h he) i

#print axioms degree_bound
#print axioms constant_of_zero_derivatives
#print axioms eval_chain
#print axioms independent_of_gradient
#print axioms independent_of_derivations
end TinyGeneric
end
